/-
  lib/AOmega6Q5HBox.lean — T46 shared library: the certificate tree with holes of AOmega6Q5H above the chunks (1141 inner nodes, 74 holes, 822 chunks in 58 modules, 1111082 nodes in all).
  Lean 4 core only, proofs by hand (kernel evaluation of the checker), no axioms.
-/
import lib.ABoxHole
import lib.AOmega6Q5HC00
import lib.AOmega6Q5HC01
import lib.AOmega6Q5HC02
import lib.AOmega6Q5HC03
import lib.AOmega6Q5HC04
import lib.AOmega6Q5HC05
import lib.AOmega6Q5HC06
import lib.AOmega6Q5HC07
import lib.AOmega6Q5HC08
import lib.AOmega6Q5HC09
import lib.AOmega6Q5HC10
import lib.AOmega6Q5HC11
import lib.AOmega6Q5HC12
import lib.AOmega6Q5HC13
import lib.AOmega6Q5HC14
import lib.AOmega6Q5HC15
import lib.AOmega6Q5HC16
import lib.AOmega6Q5HC17
import lib.AOmega6Q5HC18
import lib.AOmega6Q5HC19
import lib.AOmega6Q5HC20
import lib.AOmega6Q5HC21
import lib.AOmega6Q5HC22
import lib.AOmega6Q5HC23
import lib.AOmega6Q5HC24
import lib.AOmega6Q5HC25
import lib.AOmega6Q5HC26
import lib.AOmega6Q5HC27
import lib.AOmega6Q5HC28
import lib.AOmega6Q5HC29
import lib.AOmega6Q5HC30
import lib.AOmega6Q5HC31
import lib.AOmega6Q5HC32
import lib.AOmega6Q5HC33
import lib.AOmega6Q5HC34
import lib.AOmega6Q5HC35
import lib.AOmega6Q5HC36
import lib.AOmega6Q5HC37
import lib.AOmega6Q5HC38
import lib.AOmega6Q5HC39
import lib.AOmega6Q5HC40
import lib.AOmega6Q5HC41
import lib.AOmega6Q5HC42
import lib.AOmega6Q5HC43
import lib.AOmega6Q5HC44
import lib.AOmega6Q5HC45
import lib.AOmega6Q5HC46
import lib.AOmega6Q5HC47
import lib.AOmega6Q5HC48
import lib.AOmega6Q5HC49
import lib.AOmega6Q5HC50
import lib.AOmega6Q5HC51
import lib.AOmega6Q5HC52
import lib.AOmega6Q5HC53
import lib.AOmega6Q5HC54
import lib.AOmega6Q5HC55
import lib.AOmega6Q5HC56
import lib.AOmega6Q5HC57

set_option maxRecDepth 100000

namespace LibAOmega6Q5HBox
open LibABoxRange LibABoxHole

/-- The hole boxes (cells not covered by this certificate). -/
def holes : List (List RB) := [[⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨73, none, 1, none⟩, ⟨74, none, 1, none⟩], [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨100, (some 100), 1, none⟩, ⟨101, none, 1, none⟩, ⟨102, none, 1, none⟩], [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨102, (some 102), 1, none⟩, ⟨103, none, 1, none⟩, ⟨104, none, 1, none⟩], [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨106, (some 106), 1, none⟩, ⟨107, none, 1, none⟩, ⟨108, none, 1, none⟩], [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨108, (some 108), 1, none⟩, ⟨109, none, 1, none⟩, ⟨110, none, 1, none⟩], [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨112, (some 112), 1, none⟩, ⟨113, none, 1, none⟩, ⟨114, none, 1, none⟩], [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨126, (some 126), 1, none⟩, ⟨127, none, 1, none⟩, ⟨128, none, 1, none⟩], [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨130, (some 130), 1, none⟩, ⟨131, none, 1, none⟩, ⟨132, none, 1, none⟩], [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨137, none, 1, none⟩, ⟨138, none, 1, none⟩], [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨139, none, 1, none⟩, ⟨140, none, 1, none⟩], [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨148, (some 148), 1, none⟩, ⟨149, none, 1, none⟩, ⟨150, none, 1, none⟩], [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨151, none, 1, none⟩, ⟨152, none, 1, none⟩], [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨156, (some 156), 1, none⟩, ⟨157, none, 1, none⟩, ⟨158, none, 1, none⟩], [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨163, none, 1, none⟩, ⟨164, none, 1, none⟩], [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨167, none, 1, none⟩, ⟨168, none, 1, none⟩], [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨173, none, 1, none⟩, ⟨174, none, 1, none⟩], [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨178, (some 178), 1, none⟩, ⟨179, none, 1, none⟩, ⟨180, none, 1, none⟩], [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨180, (some 180), 1, none⟩, ⟨181, none, 1, none⟩, ⟨182, none, 1, none⟩], [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨196, (some 196), 1, none⟩, ⟨197, none, 1, none⟩, ⟨198, none, 1, none⟩], [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨40, (some 40), 1, none⟩, ⟨41, none, 1, none⟩, ⟨42, none, 1, none⟩], [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨42, (some 42), 1, none⟩, ⟨43, none, 1, none⟩, ⟨44, none, 1, none⟩], [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨46, (some 46), 1, none⟩, ⟨47, none, 1, none⟩, ⟨48, none, 1, none⟩], [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨53, none, 1, none⟩, ⟨54, none, 1, none⟩], [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨61, none, 1, none⟩, ⟨62, none, 1, none⟩], [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨70, (some 70), 1, none⟩, ⟨71, none, 1, none⟩, ⟨72, none, 1, none⟩], [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨23, none, 1, none⟩, ⟨24, none, 1, none⟩], [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨40, (some 40), 1, none⟩, ⟨41, none, 1, none⟩, ⟨42, none, 1, none⟩], [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨137, none, 1, none⟩, ⟨138, none, 1, none⟩], [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨139, none, 1, none⟩, ⟨140, none, 1, none⟩], [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨148, (some 148), 1, none⟩, ⟨149, none, 1, none⟩, ⟨150, none, 1, none⟩], [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨151, none, 1, none⟩, ⟨152, none, 1, none⟩], [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨156, (some 156), 1, none⟩, ⟨157, none, 1, none⟩, ⟨158, none, 1, none⟩], [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨163, none, 1, none⟩, ⟨164, none, 1, none⟩], [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨167, none, 1, none⟩, ⟨168, none, 1, none⟩], [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨173, none, 1, none⟩, ⟨174, none, 1, none⟩], [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨178, (some 178), 1, none⟩, ⟨179, none, 1, none⟩, ⟨180, none, 1, none⟩], [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨180, (some 180), 1, none⟩, ⟨181, none, 1, none⟩, ⟨182, none, 1, none⟩], [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨191, none, 1, none⟩, ⟨192, none, 1, none⟩], [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨192, (some 192), 1, none⟩, ⟨193, none, 1, none⟩, ⟨194, none, 1, none⟩], [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨196, (some 196), 1, none⟩, ⟨197, none, 1, none⟩, ⟨198, none, 1, none⟩], [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨198, (some 198), 1, none⟩, ⟨199, none, 1, none⟩, ⟨200, none, 1, none⟩], [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨200, none, 1, none⟩, ⟨201, none, 1, none⟩, ⟨202, none, 1, none⟩], [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨96, (some 96), 1, none⟩, ⟨97, none, 1, none⟩, ⟨98, none, 1, none⟩], [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨100, (some 100), 1, none⟩, ⟨101, none, 1, none⟩, ⟨102, none, 1, none⟩], [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨102, (some 102), 1, none⟩, ⟨103, none, 1, none⟩, ⟨104, none, 1, none⟩], [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨106, (some 106), 1, none⟩, ⟨107, none, 1, none⟩, ⟨108, none, 1, none⟩], [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨108, (some 108), 1, none⟩, ⟨109, none, 1, none⟩, ⟨110, none, 1, none⟩], [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨112, (some 112), 1, none⟩, ⟨113, none, 1, none⟩, ⟨114, none, 1, none⟩], [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨126, (some 126), 1, none⟩, ⟨127, none, 1, none⟩, ⟨128, none, 1, none⟩], [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨130, (some 130), 1, none⟩, ⟨131, none, 1, none⟩, ⟨132, none, 1, none⟩], [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨137, none, 1, none⟩, ⟨138, none, 1, none⟩], [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨139, none, 1, none⟩, ⟨140, none, 1, none⟩], [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨148, (some 148), 1, none⟩, ⟨149, none, 1, none⟩, ⟨150, none, 1, none⟩], [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨151, none, 1, none⟩, ⟨152, none, 1, none⟩], [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨163, none, 1, none⟩, ⟨164, none, 1, none⟩], [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨167, none, 1, none⟩, ⟨168, none, 1, none⟩], [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨191, none, 1, none⟩, ⟨192, none, 1, none⟩], [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨53, none, 1, none⟩, ⟨54, none, 1, none⟩], [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨58, (some 58), 1, none⟩, ⟨59, none, 1, none⟩, ⟨60, none, 1, none⟩], [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨61, none, 1, none⟩, ⟨62, none, 1, none⟩], [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨66, (some 66), 1, none⟩, ⟨67, none, 1, none⟩, ⟨68, none, 1, none⟩], [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨78, (some 78), 1, none⟩, ⟨79, none, 1, none⟩, ⟨80, none, 1, none⟩], [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨82, (some 82), 1, none⟩, ⟨83, none, 1, none⟩, ⟨84, none, 1, none⟩], [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨88, (some 88), 1, none⟩, ⟨89, none, 1, none⟩, ⟨90, none, 1, none⟩], [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨96, (some 96), 1, none⟩, ⟨97, none, 1, none⟩, ⟨98, none, 1, none⟩], [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨31, none, 1, none⟩, ⟨32, none, 1, none⟩], [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨37, none, 1, none⟩, ⟨38, none, 1, none⟩], [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨40, (some 40), 1, none⟩, ⟨41, none, 1, none⟩, ⟨42, none, 1, none⟩], [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨46, (some 46), 1, none⟩, ⟨47, none, 1, none⟩, ⟨48, none, 1, none⟩], [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨53, none, 1, none⟩, ⟨54, none, 1, none⟩], [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨37, none, 1, none⟩, ⟨38, none, 1, none⟩], [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨42, (some 42), 1, none⟩, ⟨43, none, 1, none⟩, ⟨44, none, 1, none⟩], [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨53, none, 1, none⟩, ⟨54, none, 1, none⟩], [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨37, none, 1, none⟩, ⟨38, none, 1, none⟩, ⟨39, none, 1, none⟩]]

def hc1 : HCert := HCert.base LibAOmega6Q5HC00.c1
theorem hok1 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨5, (some 5), 1, none⟩, ⟨6, none, 1, none⟩, ⟨7, none, 1, none⟩, ⟨8, none, 1, none⟩] hc1 = true := base_okH LibAOmega6Q5HC00.ok1

def hc3 : HCert := HCert.base LibAOmega6Q5HC00.c3
theorem hok3 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨6, none, 1, none⟩, ⟨7, none, 1, none⟩, ⟨8, none, 1, none⟩] hc3 = true := base_okH LibAOmega6Q5HC00.ok3

def hc5 : HCert := HCert.base LibAOmega6Q5HC00.c5
theorem hok5 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨7, (some 9), 1, none⟩, ⟨6, none, 1, none⟩, ⟨7, none, 1, none⟩, ⟨8, none, 1, none⟩] hc5 = true := base_okH LibAOmega6Q5HC00.ok5

def hc11 : HCert := HCert.base LibAOmega6Q5HC00.c11
theorem hok11 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨11, (some 11), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc11 = true := base_okH LibAOmega6Q5HC00.ok11

def hc13 : HCert := HCert.base LibAOmega6Q5HC00.c13
theorem hok13 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc13 = true := base_okH LibAOmega6Q5HC00.ok13

def hc15 : HCert := HCert.base LibAOmega6Q5HC00.c15
theorem hok15 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨13, (some 15), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc15 = true := base_okH LibAOmega6Q5HC00.ok15

def hc17 : HCert := HCert.base LibAOmega6Q5HC00.c17
theorem hok17 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc17 = true := base_okH LibAOmega6Q5HC00.ok17

def hc19 : HCert := HCert.base LibAOmega6Q5HC00.c19
theorem hok19 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨17, (some 17), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc19 = true := base_okH LibAOmega6Q5HC00.ok19

def hc21 : HCert := HCert.base LibAOmega6Q5HC00.c21
theorem hok21 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc21 = true := base_okH LibAOmega6Q5HC00.ok21

def hc23 : HCert := HCert.base LibAOmega6Q5HC00.c23
theorem hok23 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨19, (some 21), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc23 = true := base_okH LibAOmega6Q5HC00.ok23

def hc25 : HCert := HCert.base LibAOmega6Q5HC00.c25
theorem hok25 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc25 = true := base_okH LibAOmega6Q5HC00.ok25

def hc27 : HCert := HCert.base LibAOmega6Q5HC00.c27
theorem hok27 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨23, (some 27), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc27 = true := base_okH LibAOmega6Q5HC00.ok27

def hc29 : HCert := HCert.base LibAOmega6Q5HC00.c29
theorem hok29 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc29 = true := base_okH LibAOmega6Q5HC00.ok29

def hc31 : HCert := HCert.base LibAOmega6Q5HC00.c31
theorem hok31 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨29, (some 29), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc31 = true := base_okH LibAOmega6Q5HC00.ok31

def hc33 : HCert := HCert.base LibAOmega6Q5HC00.c33
theorem hok33 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc33 = true := base_okH LibAOmega6Q5HC00.ok33

def hc35 : HCert := HCert.base LibAOmega6Q5HC00.c35
theorem hok35 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨31, (some 35), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc35 = true := base_okH LibAOmega6Q5HC00.ok35

def hc37 : HCert := HCert.base LibAOmega6Q5HC00.c37
theorem hok37 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc37 = true := base_okH LibAOmega6Q5HC00.ok37

def hc39 : HCert := HCert.base LibAOmega6Q5HC00.c39
theorem hok39 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨37, (some 39), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc39 = true := base_okH LibAOmega6Q5HC00.ok39

def hc41 : HCert := HCert.base LibAOmega6Q5HC00.c41
theorem hok41 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨40, (some 40), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc41 = true := base_okH LibAOmega6Q5HC00.ok41

def hc43 : HCert := HCert.base LibAOmega6Q5HC00.c43
theorem hok43 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨41, (some 41), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc43 = true := base_okH LibAOmega6Q5HC00.ok43

def hc45 : HCert := HCert.base LibAOmega6Q5HC00.c45
theorem hok45 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨42, (some 42), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc45 = true := base_okH LibAOmega6Q5HC00.ok45

def hc47 : HCert := HCert.base LibAOmega6Q5HC00.c47
theorem hok47 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨43, (some 45), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc47 = true := base_okH LibAOmega6Q5HC00.ok47

def hc49 : HCert := HCert.base LibAOmega6Q5HC00.c49
theorem hok49 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨46, (some 46), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc49 = true := base_okH LibAOmega6Q5HC00.ok49

def hc51 : HCert := HCert.base LibAOmega6Q5HC00.c51
theorem hok51 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨47, (some 51), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc51 = true := base_okH LibAOmega6Q5HC00.ok51

def hc53 : HCert := HCert.base LibAOmega6Q5HC00.c53
theorem hok53 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc53 = true := base_okH LibAOmega6Q5HC00.ok53

def hc55 : HCert := HCert.base LibAOmega6Q5HC00.c55
theorem hok55 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨53, (some 57), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc55 = true := base_okH LibAOmega6Q5HC00.ok55

def hc57 : HCert := HCert.base LibAOmega6Q5HC00.c57
theorem hok57 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨58, (some 58), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc57 = true := base_okH LibAOmega6Q5HC00.ok57

def hc59 : HCert := HCert.base LibAOmega6Q5HC00.c59
theorem hok59 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨59, (some 59), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc59 = true := base_okH LibAOmega6Q5HC00.ok59

def hc61 : HCert := HCert.base LibAOmega6Q5HC00.c61
theorem hok61 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc61 = true := base_okH LibAOmega6Q5HC00.ok61

def hc63 : HCert := HCert.base LibAOmega6Q5HC00.c63
theorem hok63 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨61, (some 65), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc63 = true := base_okH LibAOmega6Q5HC00.ok63

def hc65 : HCert := HCert.base LibAOmega6Q5HC00.c65
theorem hok65 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨66, (some 66), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc65 = true := base_okH LibAOmega6Q5HC00.ok65

def hc67 : HCert := HCert.base LibAOmega6Q5HC00.c67
theorem hok67 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨67, (some 69), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc67 = true := base_okH LibAOmega6Q5HC00.ok67

def hc69 : HCert := HCert.base LibAOmega6Q5HC00.c69
theorem hok69 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨70, (some 70), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc69 = true := base_okH LibAOmega6Q5HC00.ok69

def hc71 : HCert := HCert.base LibAOmega6Q5HC00.c71
theorem hok71 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨71, (some 71), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc71 = true := base_okH LibAOmega6Q5HC00.ok71

def hc77 : HCert := HCert.base LibAOmega6Q5HC00.c77
theorem hok77 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨73, (some 77), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc77 = true := base_okH LibAOmega6Q5HC00.ok77

def hc79 : HCert := HCert.base LibAOmega6Q5HC00.c79
theorem hok79 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨78, (some 78), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc79 = true := base_okH LibAOmega6Q5HC00.ok79

def hc81 : HCert := HCert.base LibAOmega6Q5HC00.c81
theorem hok81 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨79, (some 81), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc81 = true := base_okH LibAOmega6Q5HC00.ok81

def hc83 : HCert := HCert.base LibAOmega6Q5HC01.c83
theorem hok83 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨82, (some 82), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc83 = true := base_okH LibAOmega6Q5HC01.ok83

def hc85 : HCert := HCert.base LibAOmega6Q5HC01.c85
theorem hok85 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨83, (some 87), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc85 = true := base_okH LibAOmega6Q5HC01.ok85

def hc87 : HCert := HCert.base LibAOmega6Q5HC02.c87
theorem hok87 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨88, (some 88), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc87 = true := base_okH LibAOmega6Q5HC02.ok87

def hc89 : HCert := HCert.base LibAOmega6Q5HC02.c89
theorem hok89 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨89, (some 95), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc89 = true := base_okH LibAOmega6Q5HC02.ok89

def hc91 : HCert := HCert.base LibAOmega6Q5HC02.c91
theorem hok91 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨96, (some 96), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc91 = true := base_okH LibAOmega6Q5HC02.ok91

def hc93 : HCert := HCert.base LibAOmega6Q5HC02.c93
theorem hok93 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨97, (some 99), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc93 = true := base_okH LibAOmega6Q5HC02.ok93

def hc99 : HCert := HCert.base LibAOmega6Q5HC02.c99
theorem hok99 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨101, (some 101), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc99 = true := base_okH LibAOmega6Q5HC02.ok99

def hc105 : HCert := HCert.base LibAOmega6Q5HC02.c105
theorem hok105 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨103, (some 105), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc105 = true := base_okH LibAOmega6Q5HC02.ok105

def hc111 : HCert := HCert.base LibAOmega6Q5HC02.c111
theorem hok111 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨107, (some 107), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc111 = true := base_okH LibAOmega6Q5HC02.ok111

def hc117 : HCert := HCert.base LibAOmega6Q5HC02.c117
theorem hok117 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨109, (some 111), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc117 = true := base_okH LibAOmega6Q5HC02.ok117

def hc123 : HCert := HCert.base LibAOmega6Q5HC02.c123
theorem hok123 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨113, (some 125), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc123 = true := base_okH LibAOmega6Q5HC02.ok123

def hc129 : HCert := HCert.base LibAOmega6Q5HC02.c129
theorem hok129 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨127, (some 129), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc129 = true := base_okH LibAOmega6Q5HC02.ok129

def hc135 : HCert := HCert.base LibAOmega6Q5HC02.c135
theorem hok135 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨131, (some 135), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc135 = true := base_okH LibAOmega6Q5HC02.ok135

def hc141 : HCert := HCert.base LibAOmega6Q5HC02.c141
theorem hok141 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨137, (some 137), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc141 = true := base_okH LibAOmega6Q5HC02.ok141

def hc147 : HCert := HCert.base LibAOmega6Q5HC02.c147
theorem hok147 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨139, (some 147), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc147 = true := base_okH LibAOmega6Q5HC02.ok147

def hc153 : HCert := HCert.base LibAOmega6Q5HC02.c153
theorem hok153 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨149, (some 149), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc153 = true := base_okH LibAOmega6Q5HC02.ok153

def hc159 : HCert := HCert.base LibAOmega6Q5HC02.c159
theorem hok159 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨151, (some 155), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc159 = true := base_okH LibAOmega6Q5HC02.ok159

def hc165 : HCert := HCert.base LibAOmega6Q5HC02.c165
theorem hok165 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨157, (some 161), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc165 = true := base_okH LibAOmega6Q5HC02.ok165

def hc171 : HCert := HCert.base LibAOmega6Q5HC02.c171
theorem hok171 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨163, (some 165), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc171 = true := base_okH LibAOmega6Q5HC02.ok171

def hc177 : HCert := HCert.base LibAOmega6Q5HC02.c177
theorem hok177 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨167, (some 171), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc177 = true := base_okH LibAOmega6Q5HC02.ok177

def hc183 : HCert := HCert.base LibAOmega6Q5HC02.c183
theorem hok183 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨173, (some 177), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc183 = true := base_okH LibAOmega6Q5HC02.ok183

def hc189 : HCert := HCert.base LibAOmega6Q5HC02.c189
theorem hok189 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨179, (some 179), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc189 = true := base_okH LibAOmega6Q5HC02.ok189

def hc195 : HCert := HCert.base LibAOmega6Q5HC02.c195
theorem hok195 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨181, (some 189), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc195 = true := base_okH LibAOmega6Q5HC02.ok195

def hc200 : HCert := HCert.base LibAOmega6Q5HC02.c200
theorem hok200 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨191, (some 191), 1, none⟩, ⟨192, none, 1, none⟩] hc200 = true := base_okH LibAOmega6Q5HC02.ok200

def hc203 : HCert := HCert.base LibAOmega6Q5HC02.c203
theorem hok203 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨192, none, 1, none⟩, ⟨193, (some 195), 1, none⟩] hc203 = true := base_okH LibAOmega6Q5HC02.ok203

def hc205 : HCert := HCert.base LibAOmega6Q5HC02.c205
theorem hok205 : checkH holes [⟨2, (some 2), 1, (some 1)⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨192, none, 1, none⟩, ⟨196, none, 1, none⟩] hc205 = true := base_okH LibAOmega6Q5HC02.ok205

def hc207 : HCert := HCert.base LibAOmega6Q5HC02.c207
theorem hok207 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, (some 1)⟩, ⟨190, (some 190), 1, none⟩, ⟨192, none, 1, none⟩, ⟨196, none, 1, none⟩] hc207 = true := base_okH LibAOmega6Q5HC02.ok207

def hc209 : HCert := HCert.base LibAOmega6Q5HC02.c209
theorem hok209 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 2, none⟩, ⟨190, (some 190), 1, (some 1)⟩, ⟨192, none, 1, none⟩, ⟨196, none, 1, none⟩] hc209 = true := base_okH LibAOmega6Q5HC02.ok209

def hc212 : HCert := HCert.base LibAOmega6Q5HC02.c212
theorem hok212 : checkH holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨190, (some 190), 2, none⟩, ⟨192, none, 1, none⟩, ⟨196, none, 1, none⟩] hc212 = true := base_okH LibAOmega6Q5HC02.ok212

def hc214 : HCert := HCert.base LibAOmega6Q5HC02.c214
theorem hok214 : checkH holes [⟨2, (some 2), 3, (some 3)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨190, (some 190), 2, none⟩, ⟨192, none, 1, none⟩, ⟨196, none, 1, none⟩] hc214 = true := base_okH LibAOmega6Q5HC02.ok214

def hc216 : HCert := HCert.base LibAOmega6Q5HC02.c216
theorem hok216 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, (some 2)⟩, ⟨190, (some 190), 2, none⟩, ⟨192, none, 1, none⟩, ⟨196, none, 1, none⟩] hc216 = true := base_okH LibAOmega6Q5HC02.ok216

def hc218 : HCert := HCert.base LibAOmega6Q5HC02.c218
theorem hok218 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 3, (some 3)⟩, ⟨190, (some 190), 2, none⟩, ⟨192, none, 1, none⟩, ⟨196, none, 1, none⟩] hc218 = true := base_okH LibAOmega6Q5HC02.ok218

def hc220 : HCert := HCert.base LibAOmega6Q5HC02.c220
theorem hok220 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨190, (some 190), 2, (some 2)⟩, ⟨192, none, 1, none⟩, ⟨196, none, 1, none⟩] hc220 = true := base_okH LibAOmega6Q5HC02.ok220

def hc222 : HCert := HCert.base LibAOmega6Q5HC02.c222
theorem hok222 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨190, (some 190), 3, (some 3)⟩, ⟨192, none, 1, none⟩, ⟨196, none, 1, none⟩] hc222 = true := base_okH LibAOmega6Q5HC02.ok222

def hc224 : HCert := HCert.base LibAOmega6Q5HC02.c224
theorem hok224 : checkH holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨190, (some 190), 4, none⟩, ⟨192, none, 1, none⟩, ⟨196, none, 1, none⟩] hc224 = true := base_okH LibAOmega6Q5HC02.ok224

def hc226 : HCert := HCert.base LibAOmega6Q5HC02.c226
theorem hok226 : checkH holes [⟨2, (some 2), 5, (some 5)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨190, (some 190), 4, none⟩, ⟨192, none, 1, none⟩, ⟨196, none, 1, none⟩] hc226 = true := base_okH LibAOmega6Q5HC02.ok226

def hc228 : HCert := HCert.base LibAOmega6Q5HC02.c228
theorem hok228 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, (some 4)⟩, ⟨190, (some 190), 4, none⟩, ⟨192, none, 1, none⟩, ⟨196, none, 1, none⟩] hc228 = true := base_okH LibAOmega6Q5HC02.ok228

def hc230 : HCert := HCert.base LibAOmega6Q5HC02.c230
theorem hok230 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 5, (some 5)⟩, ⟨190, (some 190), 4, none⟩, ⟨192, none, 1, none⟩, ⟨196, none, 1, none⟩] hc230 = true := base_okH LibAOmega6Q5HC02.ok230

def hc232 : HCert := HCert.base LibAOmega6Q5HC02.c232
theorem hok232 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨190, (some 190), 4, (some 4)⟩, ⟨192, none, 1, none⟩, ⟨196, none, 1, none⟩] hc232 = true := base_okH LibAOmega6Q5HC02.ok232

def hc234 : HCert := HCert.base LibAOmega6Q5HC02.c234
theorem hok234 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨190, (some 190), 5, (some 5)⟩, ⟨192, none, 1, none⟩, ⟨196, none, 1, none⟩] hc234 = true := base_okH LibAOmega6Q5HC02.ok234

def hc236 : HCert := HCert.base LibAOmega6Q5HC02.c236
theorem hok236 : checkH holes [⟨2, (some 2), 6, (some 6)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨190, (some 190), 6, none⟩, ⟨192, none, 1, none⟩, ⟨196, none, 1, none⟩] hc236 = true := base_okH LibAOmega6Q5HC02.ok236

def hc238 : HCert := HCert.base LibAOmega6Q5HC02.c238
theorem hok238 : checkH holes [⟨2, (some 2), 7, (some 7)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨190, (some 190), 6, none⟩, ⟨192, none, 1, none⟩, ⟨196, none, 1, none⟩] hc238 = true := base_okH LibAOmega6Q5HC02.ok238

def hc240 : HCert := HCert.base LibAOmega6Q5HC02.c240
theorem hok240 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, (some 6)⟩, ⟨190, (some 190), 6, none⟩, ⟨192, none, 1, none⟩, ⟨196, none, 1, none⟩] hc240 = true := base_okH LibAOmega6Q5HC02.ok240

def hc242 : HCert := HCert.base LibAOmega6Q5HC02.c242
theorem hok242 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 7, (some 7)⟩, ⟨190, (some 190), 6, none⟩, ⟨192, none, 1, none⟩, ⟨196, none, 1, none⟩] hc242 = true := base_okH LibAOmega6Q5HC02.ok242

def hc244 : HCert := HCert.base LibAOmega6Q5HC02.c244
theorem hok244 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 6, (some 6)⟩, ⟨192, none, 1, none⟩, ⟨196, none, 1, none⟩] hc244 = true := base_okH LibAOmega6Q5HC02.ok244

def hc246 : HCert := HCert.base LibAOmega6Q5HC02.c246
theorem hok246 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 7, (some 7)⟩, ⟨192, none, 1, none⟩, ⟨196, none, 1, none⟩] hc246 = true := base_okH LibAOmega6Q5HC02.ok246

def hc256 : HCert := HCert.base LibAOmega6Q5HC02.c256
theorem hok256 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 201), 1, none⟩, ⟨196, none, 1, none⟩] hc256 = true := base_okH LibAOmega6Q5HC02.ok256

def hc259 : HCert := HCert.base LibAOmega6Q5HC02.c259
theorem hok259 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨202, (some 209), 1, none⟩, ⟨203, none, 1, none⟩] hc259 = true := base_okH LibAOmega6Q5HC02.ok259

def hc262 : HCert := HCert.base LibAOmega6Q5HC02.c262
theorem hok262 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨210, (some 210), 1, none⟩, ⟨211, (some 221), 1, none⟩] hc262 = true := base_okH LibAOmega6Q5HC02.ok262

def hc264 : HCert := HCert.base LibAOmega6Q5HC02.c264
theorem hok264 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨210, (some 210), 1, (some 1)⟩, ⟨222, none, 1, none⟩] hc264 = true := base_okH LibAOmega6Q5HC02.ok264

def hc266 : HCert := HCert.base LibAOmega6Q5HC02.c266
theorem hok266 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨210, (some 210), 2, (some 2)⟩, ⟨222, none, 1, none⟩] hc266 = true := base_okH LibAOmega6Q5HC02.ok266

def hc268 : HCert := HCert.base LibAOmega6Q5HC02.c268
theorem hok268 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨210, (some 210), 3, (some 3)⟩, ⟨222, none, 1, none⟩] hc268 = true := base_okH LibAOmega6Q5HC02.ok268

def hc270 : HCert := HCert.base LibAOmega6Q5HC02.c270
theorem hok270 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨210, (some 210), 4, (some 4)⟩, ⟨222, none, 1, none⟩] hc270 = true := base_okH LibAOmega6Q5HC02.ok270

def hc272 : HCert := HCert.base LibAOmega6Q5HC02.c272
theorem hok272 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨210, (some 210), 5, (some 5)⟩, ⟨222, none, 1, none⟩] hc272 = true := base_okH LibAOmega6Q5HC02.ok272

def hc274 : HCert := HCert.base LibAOmega6Q5HC02.c274
theorem hok274 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨210, (some 210), 6, (some 6)⟩, ⟨222, none, 1, none⟩] hc274 = true := base_okH LibAOmega6Q5HC02.ok274

def hc276 : HCert := HCert.base LibAOmega6Q5HC02.c276
theorem hok276 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨210, (some 210), 7, (some 7)⟩, ⟨222, none, 1, none⟩] hc276 = true := base_okH LibAOmega6Q5HC02.ok276

def hc278 : HCert := HCert.base LibAOmega6Q5HC02.c278
theorem hok278 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨210, (some 210), 8, none⟩, ⟨222, (some 445), 1, none⟩] hc278 = true := base_okH LibAOmega6Q5HC02.ok278

def hc280 : HCert := HCert.base LibAOmega6Q5HC02.c280
theorem hok280 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨210, (some 210), 8, none⟩, ⟨446, (some 447), 1, none⟩] hc280 = true := base_okH LibAOmega6Q5HC02.ok280

def hc282 : HCert := HCert.base LibAOmega6Q5HC02.c282
theorem hok282 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨210, (some 210), 8, none⟩, ⟨448, (some 897), 1, none⟩] hc282 = true := base_okH LibAOmega6Q5HC02.ok282

def hc284 : HCert := HCert.base LibAOmega6Q5HC02.c284
theorem hok284 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨210, (some 210), 8, none⟩, ⟨898, (some 905), 1, none⟩] hc284 = true := base_okH LibAOmega6Q5HC02.ok284

def hc286 : HCert := HCert.base LibAOmega6Q5HC02.c286
theorem hok286 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨210, (some 210), 8, none⟩, ⟨906, (some 1813), 1, none⟩] hc286 = true := base_okH LibAOmega6Q5HC02.ok286

def hc288 : HCert := HCert.base LibAOmega6Q5HC02.c288
theorem hok288 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨210, (some 210), 8, none⟩, ⟨1814, (some 1821), 1, none⟩] hc288 = true := base_okH LibAOmega6Q5HC02.ok288

def hc290 : HCert := HCert.base LibAOmega6Q5HC02.c290
theorem hok290 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨210, (some 210), 8, none⟩, ⟨1822, (some 3645), 1, none⟩] hc290 = true := base_okH LibAOmega6Q5HC02.ok290

def hc292 : HCert := HCert.base LibAOmega6Q5HC02.c292
theorem hok292 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨210, (some 210), 8, none⟩, ⟨3646, (some 3657), 1, none⟩] hc292 = true := base_okH LibAOmega6Q5HC02.ok292

def hc294 : HCert := HCert.base LibAOmega6Q5HC02.c294
theorem hok294 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨210, (some 210), 8, none⟩, ⟨3658, (some 7317), 1, none⟩] hc294 = true := base_okH LibAOmega6Q5HC02.ok294

def hc296 : HCert := HCert.base LibAOmega6Q5HC02.c296
theorem hok296 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨210, (some 210), 8, none⟩, ⟨7318, (some 7319), 1, none⟩] hc296 = true := base_okH LibAOmega6Q5HC02.ok296

def hc298 : HCert := HCert.base LibAOmega6Q5HC03.c298
theorem hok298 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨210, (some 210), 8, none⟩, ⟨7320, (some 14641), 1, none⟩] hc298 = true := base_okH LibAOmega6Q5HC03.ok298

def hc299 : HCert := HCert.base LibAOmega6Q5HC04.c299
theorem hok299 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨210, (some 210), 8, none⟩, ⟨14642, none, 1, none⟩] hc299 = true := base_okH LibAOmega6Q5HC04.ok299

def hc300 : HCert := HCert.base LibAOmega6Q5HC04.c300
theorem hok300 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨211, (some 212), 1, none⟩, ⟨196, none, 1, none⟩] hc300 = true := base_okH LibAOmega6Q5HC04.ok300

def hc301 : HCert := HCert.base LibAOmega6Q5HC05.c301
theorem hok301 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨213, (some 232), 1, none⟩, ⟨196, none, 1, none⟩] hc301 = true := base_okH LibAOmega6Q5HC05.ok301

def hc302 : HCert := HCert.base LibAOmega6Q5HC05.c302
theorem hok302 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨233, (some 237), 1, none⟩, ⟨196, none, 1, none⟩] hc302 = true := base_okH LibAOmega6Q5HC05.ok302

def hc303 : HCert := HCert.base LibAOmega6Q5HC05.c303
theorem hok303 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨238, (some 282), 1, none⟩, ⟨196, none, 1, none⟩] hc303 = true := base_okH LibAOmega6Q5HC05.ok303

def hc304 : HCert := HCert.base LibAOmega6Q5HC05.c304
theorem hok304 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨283, (some 287), 1, none⟩, ⟨196, none, 1, none⟩] hc304 = true := base_okH LibAOmega6Q5HC05.ok304

def hc305 : HCert := HCert.base LibAOmega6Q5HC05.c305
theorem hok305 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨288, (some 382), 1, none⟩, ⟨196, none, 1, none⟩] hc305 = true := base_okH LibAOmega6Q5HC05.ok305

def hc306 : HCert := HCert.base LibAOmega6Q5HC05.c306
theorem hok306 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨383, (some 385), 1, none⟩, ⟨196, none, 1, none⟩] hc306 = true := base_okH LibAOmega6Q5HC05.ok306

def hc307 : HCert := HCert.base LibAOmega6Q5HC05.c307
theorem hok307 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨386, none, 1, none⟩, ⟨196, none, 1, none⟩] hc307 = true := base_okH LibAOmega6Q5HC05.ok307

def hc308 : HCert := HCert.base LibAOmega6Q5HC05.c308
theorem hok308 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨10, (some 10), 2, none⟩, ⟨190, (some 190), 2, none⟩, ⟨192, none, 1, none⟩, ⟨196, none, 1, none⟩] hc308 = true := base_okH LibAOmega6Q5HC05.ok308

def hc310 : HCert := HCert.base LibAOmega6Q5HC05.c310
theorem hok310 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨191, (some 191), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc310 = true := base_okH LibAOmega6Q5HC05.ok310

def hc315 : HCert := HCert.base LibAOmega6Q5HC05.c315
theorem hok315 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨192, (some 192), 1, none⟩, ⟨193, (some 195), 1, none⟩, ⟨194, none, 1, none⟩] hc315 = true := base_okH LibAOmega6Q5HC05.ok315

def hc318 : HCert := HCert.base LibAOmega6Q5HC05.c318
theorem hok318 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨192, (some 192), 1, none⟩, ⟨196, none, 1, none⟩, ⟨197, (some 197), 1, none⟩] hc318 = true := base_okH LibAOmega6Q5HC05.ok318

def hc320 : HCert := HCert.base LibAOmega6Q5HC05.c320
theorem hok320 : checkH holes [⟨2, (some 2), 1, (some 1)⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨192, (some 192), 1, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] hc320 = true := base_okH LibAOmega6Q5HC05.ok320

def hc322 : HCert := HCert.base LibAOmega6Q5HC05.c322
theorem hok322 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, (some 1)⟩, ⟨192, (some 192), 1, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] hc322 = true := base_okH LibAOmega6Q5HC05.ok322

def hc325 : HCert := HCert.base LibAOmega6Q5HC05.c325
theorem hok325 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨192, (some 192), 1, (some 1)⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] hc325 = true := base_okH LibAOmega6Q5HC05.ok325

def hc327 : HCert := HCert.base LibAOmega6Q5HC05.c327
theorem hok327 : checkH holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨192, (some 192), 2, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] hc327 = true := base_okH LibAOmega6Q5HC05.ok327

def hc329 : HCert := HCert.base LibAOmega6Q5HC05.c329
theorem hok329 : checkH holes [⟨2, (some 2), 3, (some 3)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨192, (some 192), 2, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] hc329 = true := base_okH LibAOmega6Q5HC05.ok329

def hc331 : HCert := HCert.base LibAOmega6Q5HC05.c331
theorem hok331 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, (some 2)⟩, ⟨192, (some 192), 2, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] hc331 = true := base_okH LibAOmega6Q5HC05.ok331

def hc333 : HCert := HCert.base LibAOmega6Q5HC05.c333
theorem hok333 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 3, (some 3)⟩, ⟨192, (some 192), 2, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] hc333 = true := base_okH LibAOmega6Q5HC05.ok333

def hc335 : HCert := HCert.base LibAOmega6Q5HC05.c335
theorem hok335 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨192, (some 192), 2, (some 2)⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] hc335 = true := base_okH LibAOmega6Q5HC05.ok335

def hc337 : HCert := HCert.base LibAOmega6Q5HC05.c337
theorem hok337 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨192, (some 192), 3, (some 3)⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] hc337 = true := base_okH LibAOmega6Q5HC05.ok337

def hc339 : HCert := HCert.base LibAOmega6Q5HC05.c339
theorem hok339 : checkH holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨192, (some 192), 4, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] hc339 = true := base_okH LibAOmega6Q5HC05.ok339

def hc341 : HCert := HCert.base LibAOmega6Q5HC05.c341
theorem hok341 : checkH holes [⟨2, (some 2), 5, (some 5)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨192, (some 192), 4, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] hc341 = true := base_okH LibAOmega6Q5HC05.ok341

def hc343 : HCert := HCert.base LibAOmega6Q5HC05.c343
theorem hok343 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, (some 4)⟩, ⟨192, (some 192), 4, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] hc343 = true := base_okH LibAOmega6Q5HC05.ok343

def hc345 : HCert := HCert.base LibAOmega6Q5HC05.c345
theorem hok345 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 5, (some 5)⟩, ⟨192, (some 192), 4, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] hc345 = true := base_okH LibAOmega6Q5HC05.ok345

def hc347 : HCert := HCert.base LibAOmega6Q5HC06.c347
theorem hok347 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] hc347 = true := base_okH LibAOmega6Q5HC06.ok347

def hc349 : HCert := HCert.base LibAOmega6Q5HC06.c349
theorem hok349 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨192, (some 192), 5, (some 5)⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] hc349 = true := base_okH LibAOmega6Q5HC06.ok349

def hc351 : HCert := HCert.base LibAOmega6Q5HC06.c351
theorem hok351 : checkH holes [⟨2, (some 2), 6, (some 6)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨192, (some 192), 6, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] hc351 = true := base_okH LibAOmega6Q5HC06.ok351

def hc352 : HCert := HCert.base LibAOmega6Q5HC07.c352
theorem hok352 : checkH holes [⟨2, (some 2), 7, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨192, (some 192), 6, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] hc352 = true := base_okH LibAOmega6Q5HC07.ok352

def hc353 : HCert := HCert.base LibAOmega6Q5HC07.c353
theorem hok353 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨10, (some 10), 2, none⟩, ⟨192, (some 192), 1, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] hc353 = true := base_okH LibAOmega6Q5HC07.ok353

def hc355 : HCert := HCert.base LibAOmega6Q5HC07.c355
theorem hok355 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨193, (some 195), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc355 = true := base_okH LibAOmega6Q5HC07.ok355

def hc361 : HCert := HCert.base LibAOmega6Q5HC07.c361
theorem hok361 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨197, (some 197), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc361 = true := base_okH LibAOmega6Q5HC07.ok361

def hc363 : HCert := HCert.base LibAOmega6Q5HC08.c363
theorem hok363 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨198, (some 198), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc363 = true := base_okH LibAOmega6Q5HC08.ok363

def hc365 : HCert := HCert.base LibAOmega6Q5HC08.c365
theorem hok365 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨199, (some 199), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc365 = true := base_okH LibAOmega6Q5HC08.ok365

def hc369 : HCert := HCert.base LibAOmega6Q5HC08.c369
theorem hok369 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨200, (some 209), 1, none⟩, ⟨201, none, 1, none⟩, ⟨202, none, 1, none⟩] hc369 = true := base_okH LibAOmega6Q5HC08.ok369

def hc373 : HCert := HCert.base LibAOmega6Q5HC08.c373
theorem hok373 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨210, none, 1, none⟩, ⟨211, (some 221), 1, none⟩, ⟨212, none, 1, none⟩] hc373 = true := base_okH LibAOmega6Q5HC08.ok373

def hc376 : HCert := HCert.base LibAOmega6Q5HC08.c376
theorem hok376 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨223, (some 225), 1, none⟩] hc376 = true := base_okH LibAOmega6Q5HC08.ok376

def hc378 : HCert := HCert.base LibAOmega6Q5HC08.c378
theorem hok378 : checkH holes [⟨2, (some 2), 1, (some 1)⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc378 = true := base_okH LibAOmega6Q5HC08.ok378

def hc380 : HCert := HCert.base LibAOmega6Q5HC08.c380
theorem hok380 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, (some 1)⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc380 = true := base_okH LibAOmega6Q5HC08.ok380

def hc383 : HCert := HCert.base LibAOmega6Q5HC08.c383
theorem hok383 : checkH holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc383 = true := base_okH LibAOmega6Q5HC08.ok383

def hc385 : HCert := HCert.base LibAOmega6Q5HC08.c385
theorem hok385 : checkH holes [⟨2, (some 2), 3, (some 3)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc385 = true := base_okH LibAOmega6Q5HC08.ok385

def hc387 : HCert := HCert.base LibAOmega6Q5HC08.c387
theorem hok387 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, (some 2)⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc387 = true := base_okH LibAOmega6Q5HC08.ok387

def hc389 : HCert := HCert.base LibAOmega6Q5HC08.c389
theorem hok389 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 3, (some 3)⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc389 = true := base_okH LibAOmega6Q5HC08.ok389

def hc391 : HCert := HCert.base LibAOmega6Q5HC08.c391
theorem hok391 : checkH holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc391 = true := base_okH LibAOmega6Q5HC08.ok391

def hc393 : HCert := HCert.base LibAOmega6Q5HC08.c393
theorem hok393 : checkH holes [⟨2, (some 2), 5, (some 5)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc393 = true := base_okH LibAOmega6Q5HC08.ok393

def hc395 : HCert := HCert.base LibAOmega6Q5HC08.c395
theorem hok395 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, (some 4)⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc395 = true := base_okH LibAOmega6Q5HC08.ok395

def hc397 : HCert := HCert.base LibAOmega6Q5HC08.c397
theorem hok397 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 5, (some 5)⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc397 = true := base_okH LibAOmega6Q5HC08.ok397

def hc399 : HCert := HCert.base LibAOmega6Q5HC08.c399
theorem hok399 : checkH holes [⟨2, (some 2), 6, (some 6)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc399 = true := base_okH LibAOmega6Q5HC08.ok399

def hc401 : HCert := HCert.base LibAOmega6Q5HC08.c401
theorem hok401 : checkH holes [⟨2, (some 2), 7, (some 7)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc401 = true := base_okH LibAOmega6Q5HC08.ok401

def hc403 : HCert := HCert.base LibAOmega6Q5HC08.c403
theorem hok403 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, (some 6)⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc403 = true := base_okH LibAOmega6Q5HC08.ok403

def hc405 : HCert := HCert.base LibAOmega6Q5HC08.c405
theorem hok405 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 7, (some 7)⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc405 = true := base_okH LibAOmega6Q5HC08.ok405

def hc415 : HCert := HCert.base LibAOmega6Q5HC08.c415
theorem hok415 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨210, (some 221), 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc415 = true := base_okH LibAOmega6Q5HC08.ok415

def hc416 : HCert := HCert.base LibAOmega6Q5HC09.c416
theorem hok416 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨222, (some 232), 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc416 = true := base_okH LibAOmega6Q5HC09.ok416

def hc417 : HCert := HCert.base LibAOmega6Q5HC09.c417
theorem hok417 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨233, (some 233), 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc417 = true := base_okH LibAOmega6Q5HC09.ok417

def hc418 : HCert := HCert.base LibAOmega6Q5HC10.c418
theorem hok418 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨234, (some 256), 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc418 = true := base_okH LibAOmega6Q5HC10.ok418

def hc419 : HCert := HCert.base LibAOmega6Q5HC10.c419
theorem hok419 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨257, (some 261), 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc419 = true := base_okH LibAOmega6Q5HC10.ok419

def hc420 : HCert := HCert.base LibAOmega6Q5HC11.c420
theorem hok420 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨262, (some 312), 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc420 = true := base_okH LibAOmega6Q5HC11.ok420

def hc421 : HCert := HCert.base LibAOmega6Q5HC11.c421
theorem hok421 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨313, (some 315), 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc421 = true := base_okH LibAOmega6Q5HC11.ok421

def hc422 : HCert := HCert.base LibAOmega6Q5HC11.c422
theorem hok422 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨316, (some 420), 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc422 = true := base_okH LibAOmega6Q5HC11.ok422

def hc423 : HCert := HCert.base LibAOmega6Q5HC11.c423
theorem hok423 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨421, (some 421), 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc423 = true := base_okH LibAOmega6Q5HC11.ok423

def hc424 : HCert := HCert.base LibAOmega6Q5HC11.c424
theorem hok424 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨422, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc424 = true := base_okH LibAOmega6Q5HC11.ok424

def hc425 : HCert := HCert.base LibAOmega6Q5HC11.c425
theorem hok425 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨10, (some 10), 2, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc425 = true := base_okH LibAOmega6Q5HC11.ok425

def hc427 : HCert := HCert.base LibAOmega6Q5HC11.c427
theorem hok427 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨11, (some 11), 1, none⟩, ⟨6, none, 1, none⟩, ⟨7, none, 1, none⟩, ⟨8, none, 1, none⟩] hc427 = true := base_okH LibAOmega6Q5HC11.ok427

def hc433 : HCert := HCert.base LibAOmega6Q5HC11.c433
theorem hok433 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨13, (some 15), 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc433 = true := base_okH LibAOmega6Q5HC11.ok433

def hc435 : HCert := HCert.base LibAOmega6Q5HC11.c435
theorem hok435 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc435 = true := base_okH LibAOmega6Q5HC11.ok435

def hc437 : HCert := HCert.base LibAOmega6Q5HC11.c437
theorem hok437 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨17, (some 17), 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc437 = true := base_okH LibAOmega6Q5HC11.ok437

def hc439 : HCert := HCert.base LibAOmega6Q5HC12.c439
theorem hok439 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc439 = true := base_okH LibAOmega6Q5HC12.ok439

def hc441 : HCert := HCert.base LibAOmega6Q5HC12.c441
theorem hok441 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨19, (some 21), 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc441 = true := base_okH LibAOmega6Q5HC12.ok441

def hc443 : HCert := HCert.base LibAOmega6Q5HC12.c443
theorem hok443 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc443 = true := base_okH LibAOmega6Q5HC12.ok443

def hc445 : HCert := HCert.base LibAOmega6Q5HC12.c445
theorem hok445 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨23, (some 27), 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc445 = true := base_okH LibAOmega6Q5HC12.ok445

def hc447 : HCert := HCert.base LibAOmega6Q5HC12.c447
theorem hok447 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc447 = true := base_okH LibAOmega6Q5HC12.ok447

def hc449 : HCert := HCert.base LibAOmega6Q5HC12.c449
theorem hok449 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨29, (some 29), 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc449 = true := base_okH LibAOmega6Q5HC12.ok449

def hc451 : HCert := HCert.base LibAOmega6Q5HC12.c451
theorem hok451 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc451 = true := base_okH LibAOmega6Q5HC12.ok451

def hc453 : HCert := HCert.base LibAOmega6Q5HC12.c453
theorem hok453 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨31, (some 35), 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc453 = true := base_okH LibAOmega6Q5HC12.ok453

def hc455 : HCert := HCert.base LibAOmega6Q5HC12.c455
theorem hok455 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc455 = true := base_okH LibAOmega6Q5HC12.ok455

def hc457 : HCert := HCert.base LibAOmega6Q5HC12.c457
theorem hok457 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨37, (some 39), 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc457 = true := base_okH LibAOmega6Q5HC12.ok457

def hc463 : HCert := HCert.base LibAOmega6Q5HC12.c463
theorem hok463 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨41, (some 41), 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc463 = true := base_okH LibAOmega6Q5HC12.ok463

def hc469 : HCert := HCert.base LibAOmega6Q5HC12.c469
theorem hok469 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨43, (some 45), 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc469 = true := base_okH LibAOmega6Q5HC12.ok469

def hc475 : HCert := HCert.base LibAOmega6Q5HC12.c475
theorem hok475 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨47, (some 51), 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc475 = true := base_okH LibAOmega6Q5HC12.ok475

def hc481 : HCert := HCert.base LibAOmega6Q5HC12.c481
theorem hok481 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨53, (some 57), 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc481 = true := base_okH LibAOmega6Q5HC12.ok481

def hc483 : HCert := HCert.base LibAOmega6Q5HC12.c483
theorem hok483 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨58, (some 58), 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc483 = true := base_okH LibAOmega6Q5HC12.ok483

def hc485 : HCert := HCert.base LibAOmega6Q5HC12.c485
theorem hok485 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨59, (some 59), 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc485 = true := base_okH LibAOmega6Q5HC12.ok485

def hc491 : HCert := HCert.base LibAOmega6Q5HC12.c491
theorem hok491 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨61, (some 65), 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc491 = true := base_okH LibAOmega6Q5HC12.ok491

def hc493 : HCert := HCert.base LibAOmega6Q5HC13.c493
theorem hok493 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨66, (some 66), 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc493 = true := base_okH LibAOmega6Q5HC13.ok493

def hc495 : HCert := HCert.base LibAOmega6Q5HC13.c495
theorem hok495 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨67, (some 69), 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc495 = true := base_okH LibAOmega6Q5HC13.ok495

def hc501 : HCert := HCert.base LibAOmega6Q5HC13.c501
theorem hok501 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨71, (some 71), 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc501 = true := base_okH LibAOmega6Q5HC13.ok501

def hc506 : HCert := HCert.base LibAOmega6Q5HC13.c506
theorem hok506 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨73, (some 77), 1, none⟩, ⟨74, none, 1, none⟩] hc506 = true := base_okH LibAOmega6Q5HC13.ok506

def hc509 : HCert := HCert.base LibAOmega6Q5HC13.c509
theorem hok509 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨78, none, 1, none⟩, ⟨79, (some 81), 1, none⟩] hc509 = true := base_okH LibAOmega6Q5HC13.ok509

def hc511 : HCert := HCert.base LibAOmega6Q5HC13.c511
theorem hok511 : checkH holes [⟨2, (some 2), 1, (some 1)⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] hc511 = true := base_okH LibAOmega6Q5HC13.ok511

def hc514 : HCert := HCert.base LibAOmega6Q5HC13.c514
theorem hok514 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨72, (some 72), 1, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] hc514 = true := base_okH LibAOmega6Q5HC13.ok514

def hc516 : HCert := HCert.base LibAOmega6Q5HC13.c516
theorem hok516 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, none⟩, ⟨72, (some 72), 1, (some 1)⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] hc516 = true := base_okH LibAOmega6Q5HC13.ok516

def hc518 : HCert := HCert.base LibAOmega6Q5HC13.c518
theorem hok518 : checkH holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, none⟩, ⟨72, (some 72), 2, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] hc518 = true := base_okH LibAOmega6Q5HC13.ok518

def hc520 : HCert := HCert.base LibAOmega6Q5HC13.c520
theorem hok520 : checkH holes [⟨2, (some 2), 3, (some 3)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, none⟩, ⟨72, (some 72), 2, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] hc520 = true := base_okH LibAOmega6Q5HC13.ok520

def hc522 : HCert := HCert.base LibAOmega6Q5HC13.c522
theorem hok522 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨72, (some 72), 2, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] hc522 = true := base_okH LibAOmega6Q5HC13.ok522

def hc524 : HCert := HCert.base LibAOmega6Q5HC13.c524
theorem hok524 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 3, (some 3)⟩, ⟨72, (some 72), 2, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] hc524 = true := base_okH LibAOmega6Q5HC13.ok524

def hc526 : HCert := HCert.base LibAOmega6Q5HC13.c526
theorem hok526 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 4, none⟩, ⟨72, (some 72), 2, (some 2)⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] hc526 = true := base_okH LibAOmega6Q5HC13.ok526

def hc528 : HCert := HCert.base LibAOmega6Q5HC13.c528
theorem hok528 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 4, none⟩, ⟨72, (some 72), 3, (some 3)⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] hc528 = true := base_okH LibAOmega6Q5HC13.ok528

def hc530 : HCert := HCert.base LibAOmega6Q5HC13.c530
theorem hok530 : checkH holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 4, none⟩, ⟨72, (some 72), 4, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] hc530 = true := base_okH LibAOmega6Q5HC13.ok530

def hc532 : HCert := HCert.base LibAOmega6Q5HC13.c532
theorem hok532 : checkH holes [⟨2, (some 2), 5, (some 5)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 4, none⟩, ⟨72, (some 72), 4, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] hc532 = true := base_okH LibAOmega6Q5HC13.ok532

def hc534 : HCert := HCert.base LibAOmega6Q5HC13.c534
theorem hok534 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 4, (some 4)⟩, ⟨72, (some 72), 4, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] hc534 = true := base_okH LibAOmega6Q5HC13.ok534

def hc536 : HCert := HCert.base LibAOmega6Q5HC13.c536
theorem hok536 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 5, none⟩, ⟨72, (some 72), 4, (some 4)⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] hc536 = true := base_okH LibAOmega6Q5HC13.ok536

def hc537 : HCert := HCert.base LibAOmega6Q5HC14.c537
theorem hok537 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 5, none⟩, ⟨72, (some 72), 5, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] hc537 = true := base_okH LibAOmega6Q5HC14.ok537

def hc538 : HCert := HCert.base LibAOmega6Q5HC14.c538
theorem hok538 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨12, (some 12), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] hc538 = true := base_okH LibAOmega6Q5HC14.ok538

def hc540 : HCert := HCert.base LibAOmega6Q5HC14.c540
theorem hok540 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨73, (some 77), 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc540 = true := base_okH LibAOmega6Q5HC14.ok540

def hc542 : HCert := HCert.base LibAOmega6Q5HC15.c542
theorem hok542 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨78, (some 78), 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc542 = true := base_okH LibAOmega6Q5HC15.ok542

def hc543 : HCert := HCert.base LibAOmega6Q5HC16.c543
theorem hok543 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨79, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc543 = true := base_okH LibAOmega6Q5HC16.ok543

def hc545 : HCert := HCert.base LibAOmega6Q5HC16.c545
theorem hok545 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨13, (some 15), 1, none⟩, ⟨6, none, 1, none⟩, ⟨7, none, 1, none⟩, ⟨8, none, 1, none⟩] hc545 = true := base_okH LibAOmega6Q5HC16.ok545

def hc551 : HCert := HCert.base LibAOmega6Q5HC16.c551
theorem hok551 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨17, (some 17), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc551 = true := base_okH LibAOmega6Q5HC16.ok551

def hc553 : HCert := HCert.base LibAOmega6Q5HC16.c553
theorem hok553 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc553 = true := base_okH LibAOmega6Q5HC16.ok553

def hc555 : HCert := HCert.base LibAOmega6Q5HC16.c555
theorem hok555 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨19, (some 21), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc555 = true := base_okH LibAOmega6Q5HC16.ok555

def hc561 : HCert := HCert.base LibAOmega6Q5HC16.c561
theorem hok561 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨23, (some 27), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc561 = true := base_okH LibAOmega6Q5HC16.ok561

def hc566 : HCert := HCert.base LibAOmega6Q5HC16.c566
theorem hok566 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨29, (some 29), 1, none⟩, ⟨30, none, 1, none⟩] hc566 = true := base_okH LibAOmega6Q5HC16.ok566

def hc569 : HCert := HCert.base LibAOmega6Q5HC16.c569
theorem hok569 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, none, 1, none⟩, ⟨31, (some 35), 1, none⟩] hc569 = true := base_okH LibAOmega6Q5HC16.ok569

def hc571 : HCert := HCert.base LibAOmega6Q5HC16.c571
theorem hok571 : checkH holes [⟨2, (some 2), 1, (some 1)⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, none, 1, none⟩, ⟨36, none, 1, none⟩] hc571 = true := base_okH LibAOmega6Q5HC16.ok571

def hc574 : HCert := HCert.base LibAOmega6Q5HC17.c574
theorem hok574 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨28, (some 28), 1, none⟩, ⟨30, none, 1, none⟩, ⟨36, none, 1, none⟩] hc574 = true := base_okH LibAOmega6Q5HC17.ok574

def hc575 : HCert := HCert.base LibAOmega6Q5HC18.c575
theorem hok575 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 2, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, none, 1, none⟩, ⟨36, none, 1, none⟩] hc575 = true := base_okH LibAOmega6Q5HC18.ok575

def hc576 : HCert := HCert.base LibAOmega6Q5HC18.c576
theorem hok576 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨16, (some 16), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, none, 1, none⟩, ⟨36, none, 1, none⟩] hc576 = true := base_okH LibAOmega6Q5HC18.ok576

def hc578 : HCert := HCert.base LibAOmega6Q5HC18.c578
theorem hok578 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨29, (some 29), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc578 = true := base_okH LibAOmega6Q5HC18.ok578

def hc580 : HCert := HCert.base LibAOmega6Q5HC19.c580
theorem hok580 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc580 = true := base_okH LibAOmega6Q5HC19.ok580

def hc582 : HCert := HCert.base LibAOmega6Q5HC19.c582
theorem hok582 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨31, (some 35), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc582 = true := base_okH LibAOmega6Q5HC19.ok582

def hc584 : HCert := HCert.base LibAOmega6Q5HC20.c584
theorem hok584 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc584 = true := base_okH LibAOmega6Q5HC20.ok584

def hc586 : HCert := HCert.base LibAOmega6Q5HC20.c586
theorem hok586 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨37, (some 39), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc586 = true := base_okH LibAOmega6Q5HC20.ok586

def hc592 : HCert := HCert.base LibAOmega6Q5HC20.c592
theorem hok592 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨41, (some 41), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc592 = true := base_okH LibAOmega6Q5HC20.ok592

def hc594 : HCert := HCert.base LibAOmega6Q5HC20.c594
theorem hok594 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨42, (some 42), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc594 = true := base_okH LibAOmega6Q5HC20.ok594

def hc596 : HCert := HCert.base LibAOmega6Q5HC20.c596
theorem hok596 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨43, (some 45), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc596 = true := base_okH LibAOmega6Q5HC20.ok596

def hc598 : HCert := HCert.base LibAOmega6Q5HC20.c598
theorem hok598 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨46, (some 46), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc598 = true := base_okH LibAOmega6Q5HC20.ok598

def hc600 : HCert := HCert.base LibAOmega6Q5HC20.c600
theorem hok600 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨47, (some 51), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc600 = true := base_okH LibAOmega6Q5HC20.ok600

def hc602 : HCert := HCert.base LibAOmega6Q5HC20.c602
theorem hok602 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc602 = true := base_okH LibAOmega6Q5HC20.ok602

def hc604 : HCert := HCert.base LibAOmega6Q5HC20.c604
theorem hok604 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨53, (some 57), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc604 = true := base_okH LibAOmega6Q5HC20.ok604

def hc606 : HCert := HCert.base LibAOmega6Q5HC20.c606
theorem hok606 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨58, (some 58), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc606 = true := base_okH LibAOmega6Q5HC20.ok606

def hc608 : HCert := HCert.base LibAOmega6Q5HC20.c608
theorem hok608 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨59, (some 59), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc608 = true := base_okH LibAOmega6Q5HC20.ok608

def hc610 : HCert := HCert.base LibAOmega6Q5HC20.c610
theorem hok610 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc610 = true := base_okH LibAOmega6Q5HC20.ok610

def hc612 : HCert := HCert.base LibAOmega6Q5HC20.c612
theorem hok612 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨61, (some 65), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc612 = true := base_okH LibAOmega6Q5HC20.ok612

def hc614 : HCert := HCert.base LibAOmega6Q5HC20.c614
theorem hok614 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨66, (some 66), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc614 = true := base_okH LibAOmega6Q5HC20.ok614

def hc616 : HCert := HCert.base LibAOmega6Q5HC20.c616
theorem hok616 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨67, (some 69), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc616 = true := base_okH LibAOmega6Q5HC20.ok616

def hc618 : HCert := HCert.base LibAOmega6Q5HC20.c618
theorem hok618 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨70, (some 70), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc618 = true := base_okH LibAOmega6Q5HC20.ok618

def hc620 : HCert := HCert.base LibAOmega6Q5HC20.c620
theorem hok620 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨71, (some 71), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc620 = true := base_okH LibAOmega6Q5HC20.ok620

def hc622 : HCert := HCert.base LibAOmega6Q5HC20.c622
theorem hok622 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc622 = true := base_okH LibAOmega6Q5HC20.ok622

def hc624 : HCert := HCert.base LibAOmega6Q5HC20.c624
theorem hok624 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨73, (some 77), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc624 = true := base_okH LibAOmega6Q5HC20.ok624

def hc626 : HCert := HCert.base LibAOmega6Q5HC20.c626
theorem hok626 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨78, (some 78), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc626 = true := base_okH LibAOmega6Q5HC20.ok626

def hc628 : HCert := HCert.base LibAOmega6Q5HC20.c628
theorem hok628 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨79, (some 81), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc628 = true := base_okH LibAOmega6Q5HC20.ok628

def hc630 : HCert := HCert.base LibAOmega6Q5HC20.c630
theorem hok630 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨82, (some 82), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc630 = true := base_okH LibAOmega6Q5HC20.ok630

def hc632 : HCert := HCert.base LibAOmega6Q5HC20.c632
theorem hok632 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨83, (some 87), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc632 = true := base_okH LibAOmega6Q5HC20.ok632

def hc634 : HCert := HCert.base LibAOmega6Q5HC20.c634
theorem hok634 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨88, (some 88), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc634 = true := base_okH LibAOmega6Q5HC20.ok634

def hc636 : HCert := HCert.base LibAOmega6Q5HC20.c636
theorem hok636 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨89, (some 95), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc636 = true := base_okH LibAOmega6Q5HC20.ok636

def hc638 : HCert := HCert.base LibAOmega6Q5HC20.c638
theorem hok638 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨96, (some 96), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc638 = true := base_okH LibAOmega6Q5HC20.ok638

def hc640 : HCert := HCert.base LibAOmega6Q5HC20.c640
theorem hok640 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨97, (some 99), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc640 = true := base_okH LibAOmega6Q5HC20.ok640

def hc642 : HCert := HCert.base LibAOmega6Q5HC20.c642
theorem hok642 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨100, (some 100), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc642 = true := base_okH LibAOmega6Q5HC20.ok642

def hc644 : HCert := HCert.base LibAOmega6Q5HC20.c644
theorem hok644 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨101, (some 101), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc644 = true := base_okH LibAOmega6Q5HC20.ok644

def hc646 : HCert := HCert.base LibAOmega6Q5HC20.c646
theorem hok646 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨102, (some 102), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc646 = true := base_okH LibAOmega6Q5HC20.ok646

def hc648 : HCert := HCert.base LibAOmega6Q5HC20.c648
theorem hok648 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨103, (some 105), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc648 = true := base_okH LibAOmega6Q5HC20.ok648

def hc650 : HCert := HCert.base LibAOmega6Q5HC20.c650
theorem hok650 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨106, (some 106), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc650 = true := base_okH LibAOmega6Q5HC20.ok650

def hc652 : HCert := HCert.base LibAOmega6Q5HC20.c652
theorem hok652 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨107, (some 107), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc652 = true := base_okH LibAOmega6Q5HC20.ok652

def hc654 : HCert := HCert.base LibAOmega6Q5HC20.c654
theorem hok654 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨108, (some 108), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc654 = true := base_okH LibAOmega6Q5HC20.ok654

def hc656 : HCert := HCert.base LibAOmega6Q5HC20.c656
theorem hok656 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨109, (some 111), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc656 = true := base_okH LibAOmega6Q5HC20.ok656

def hc658 : HCert := HCert.base LibAOmega6Q5HC20.c658
theorem hok658 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨112, (some 112), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc658 = true := base_okH LibAOmega6Q5HC20.ok658

def hc660 : HCert := HCert.base LibAOmega6Q5HC20.c660
theorem hok660 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨113, (some 125), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc660 = true := base_okH LibAOmega6Q5HC20.ok660

def hc662 : HCert := HCert.base LibAOmega6Q5HC20.c662
theorem hok662 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨126, (some 126), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc662 = true := base_okH LibAOmega6Q5HC20.ok662

def hc664 : HCert := HCert.base LibAOmega6Q5HC20.c664
theorem hok664 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨127, (some 129), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc664 = true := base_okH LibAOmega6Q5HC20.ok664

def hc666 : HCert := HCert.base LibAOmega6Q5HC20.c666
theorem hok666 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨130, (some 130), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc666 = true := base_okH LibAOmega6Q5HC20.ok666

def hc668 : HCert := HCert.base LibAOmega6Q5HC20.c668
theorem hok668 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨131, (some 135), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc668 = true := base_okH LibAOmega6Q5HC20.ok668

def hc674 : HCert := HCert.base LibAOmega6Q5HC20.c674
theorem hok674 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨137, (some 137), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc674 = true := base_okH LibAOmega6Q5HC20.ok674

def hc680 : HCert := HCert.base LibAOmega6Q5HC20.c680
theorem hok680 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨139, (some 147), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc680 = true := base_okH LibAOmega6Q5HC20.ok680

def hc686 : HCert := HCert.base LibAOmega6Q5HC20.c686
theorem hok686 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨149, (some 149), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc686 = true := base_okH LibAOmega6Q5HC20.ok686

def hc692 : HCert := HCert.base LibAOmega6Q5HC20.c692
theorem hok692 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨151, (some 155), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc692 = true := base_okH LibAOmega6Q5HC20.ok692

def hc698 : HCert := HCert.base LibAOmega6Q5HC20.c698
theorem hok698 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨157, (some 161), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc698 = true := base_okH LibAOmega6Q5HC20.ok698

def hc704 : HCert := HCert.base LibAOmega6Q5HC20.c704
theorem hok704 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨163, (some 165), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc704 = true := base_okH LibAOmega6Q5HC20.ok704

def hc710 : HCert := HCert.base LibAOmega6Q5HC20.c710
theorem hok710 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨167, (some 171), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc710 = true := base_okH LibAOmega6Q5HC20.ok710

def hc716 : HCert := HCert.base LibAOmega6Q5HC20.c716
theorem hok716 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨173, (some 177), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc716 = true := base_okH LibAOmega6Q5HC20.ok716

def hc722 : HCert := HCert.base LibAOmega6Q5HC20.c722
theorem hok722 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨179, (some 179), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc722 = true := base_okH LibAOmega6Q5HC20.ok722

def hc728 : HCert := HCert.base LibAOmega6Q5HC20.c728
theorem hok728 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨181, (some 189), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc728 = true := base_okH LibAOmega6Q5HC20.ok728

def hc734 : HCert := HCert.base LibAOmega6Q5HC20.c734
theorem hok734 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨191, (some 191), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc734 = true := base_okH LibAOmega6Q5HC20.ok734

def hc740 : HCert := HCert.base LibAOmega6Q5HC20.c740
theorem hok740 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨193, (some 195), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc740 = true := base_okH LibAOmega6Q5HC20.ok740

def hc746 : HCert := HCert.base LibAOmega6Q5HC20.c746
theorem hok746 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨197, (some 197), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc746 = true := base_okH LibAOmega6Q5HC20.ok746

def hc752 : HCert := HCert.base LibAOmega6Q5HC20.c752
theorem hok752 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨199, (some 199), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc752 = true := base_okH LibAOmega6Q5HC20.ok752

def hc757 : HCert := HCert.base LibAOmega6Q5HC20.c757
theorem hok757 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨17, (some 17), 1, none⟩, ⟨6, none, 1, none⟩, ⟨7, none, 1, none⟩, ⟨8, none, 1, none⟩] hc757 = true := base_okH LibAOmega6Q5HC20.ok757

def hc763 : HCert := HCert.base LibAOmega6Q5HC20.c763
theorem hok763 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨19, (some 21), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc763 = true := base_okH LibAOmega6Q5HC20.ok763

def hc768 : HCert := HCert.base LibAOmega6Q5HC20.c768
theorem hok768 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨23, (some 27), 1, none⟩, ⟨24, none, 1, none⟩] hc768 = true := base_okH LibAOmega6Q5HC20.ok768

def hc771 : HCert := HCert.base LibAOmega6Q5HC20.c771
theorem hok771 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨28, none, 1, none⟩, ⟨29, (some 29), 1, none⟩] hc771 = true := base_okH LibAOmega6Q5HC20.ok771

def hc773 : HCert := HCert.base LibAOmega6Q5HC20.c773
theorem hok773 : checkH holes [⟨2, (some 2), 1, (some 1)⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨28, none, 1, none⟩, ⟨30, none, 1, none⟩] hc773 = true := base_okH LibAOmega6Q5HC20.ok773

def hc775 : HCert := HCert.base LibAOmega6Q5HC20.c775
theorem hok775 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, (some 1)⟩, ⟨22, (some 22), 1, none⟩, ⟨28, none, 1, none⟩, ⟨30, none, 1, none⟩] hc775 = true := base_okH LibAOmega6Q5HC20.ok775

def hc777 : HCert := HCert.base LibAOmega6Q5HC20.c777
theorem hok777 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 2, none⟩, ⟨22, (some 22), 1, (some 1)⟩, ⟨28, none, 1, none⟩, ⟨30, none, 1, none⟩] hc777 = true := base_okH LibAOmega6Q5HC20.ok777

def hc780 : HCert := HCert.base LibAOmega6Q5HC20.c780
theorem hok780 : checkH holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 2, none⟩, ⟨22, (some 22), 2, none⟩, ⟨28, none, 1, none⟩, ⟨30, none, 1, none⟩] hc780 = true := base_okH LibAOmega6Q5HC20.ok780

def hc782 : HCert := HCert.base LibAOmega6Q5HC20.c782
theorem hok782 : checkH holes [⟨2, (some 2), 3, (some 3)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 2, none⟩, ⟨22, (some 22), 2, none⟩, ⟨28, none, 1, none⟩, ⟨30, none, 1, none⟩] hc782 = true := base_okH LibAOmega6Q5HC20.ok782

def hc784 : HCert := HCert.base LibAOmega6Q5HC20.c784
theorem hok784 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 2, (some 2)⟩, ⟨22, (some 22), 2, none⟩, ⟨28, none, 1, none⟩, ⟨30, none, 1, none⟩] hc784 = true := base_okH LibAOmega6Q5HC20.ok784

def hc786 : HCert := HCert.base LibAOmega6Q5HC20.c786
theorem hok786 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 3, (some 3)⟩, ⟨22, (some 22), 2, none⟩, ⟨28, none, 1, none⟩, ⟨30, none, 1, none⟩] hc786 = true := base_okH LibAOmega6Q5HC20.ok786

def hc788 : HCert := HCert.base LibAOmega6Q5HC20.c788
theorem hok788 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 4, none⟩, ⟨22, (some 22), 2, (some 2)⟩, ⟨28, none, 1, none⟩, ⟨30, none, 1, none⟩] hc788 = true := base_okH LibAOmega6Q5HC20.ok788

def hc790 : HCert := HCert.base LibAOmega6Q5HC20.c790
theorem hok790 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 4, none⟩, ⟨22, (some 22), 3, (some 3)⟩, ⟨28, none, 1, none⟩, ⟨30, none, 1, none⟩] hc790 = true := base_okH LibAOmega6Q5HC20.ok790

def hc792 : HCert := HCert.base LibAOmega6Q5HC20.c792
theorem hok792 : checkH holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 4, none⟩, ⟨22, (some 22), 4, none⟩, ⟨28, none, 1, none⟩, ⟨30, none, 1, none⟩] hc792 = true := base_okH LibAOmega6Q5HC20.ok792

def hc794 : HCert := HCert.base LibAOmega6Q5HC20.c794
theorem hok794 : checkH holes [⟨2, (some 2), 5, (some 5)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 4, none⟩, ⟨22, (some 22), 4, none⟩, ⟨28, none, 1, none⟩, ⟨30, none, 1, none⟩] hc794 = true := base_okH LibAOmega6Q5HC20.ok794

def hc796 : HCert := HCert.base LibAOmega6Q5HC20.c796
theorem hok796 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 4, (some 4)⟩, ⟨22, (some 22), 4, none⟩, ⟨28, none, 1, none⟩, ⟨30, none, 1, none⟩] hc796 = true := base_okH LibAOmega6Q5HC20.ok796

def hc798 : HCert := HCert.base LibAOmega6Q5HC20.c798
theorem hok798 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 5, (some 5)⟩, ⟨22, (some 22), 4, none⟩, ⟨28, none, 1, none⟩, ⟨30, none, 1, none⟩] hc798 = true := base_okH LibAOmega6Q5HC20.ok798

def hc800 : HCert := HCert.base LibAOmega6Q5HC20.c800
theorem hok800 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 6, none⟩, ⟨22, (some 22), 4, (some 4)⟩, ⟨28, none, 1, none⟩, ⟨30, none, 1, none⟩] hc800 = true := base_okH LibAOmega6Q5HC20.ok800

def hc802 : HCert := HCert.base LibAOmega6Q5HC20.c802
theorem hok802 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 6, none⟩, ⟨22, (some 22), 5, (some 5)⟩, ⟨28, none, 1, none⟩, ⟨30, none, 1, none⟩] hc802 = true := base_okH LibAOmega6Q5HC20.ok802

def hc804 : HCert := HCert.base LibAOmega6Q5HC20.c804
theorem hok804 : checkH holes [⟨2, (some 2), 6, (some 6)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 6, none⟩, ⟨22, (some 22), 6, none⟩, ⟨28, none, 1, none⟩, ⟨30, none, 1, none⟩] hc804 = true := base_okH LibAOmega6Q5HC20.ok804

def hc806 : HCert := HCert.base LibAOmega6Q5HC20.c806
theorem hok806 : checkH holes [⟨2, (some 2), 7, (some 7)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 6, none⟩, ⟨22, (some 22), 6, none⟩, ⟨28, none, 1, none⟩, ⟨30, none, 1, none⟩] hc806 = true := base_okH LibAOmega6Q5HC20.ok806

def hc808 : HCert := HCert.base LibAOmega6Q5HC20.c808
theorem hok808 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 6, (some 6)⟩, ⟨22, (some 22), 6, none⟩, ⟨28, none, 1, none⟩, ⟨30, none, 1, none⟩] hc808 = true := base_okH LibAOmega6Q5HC20.ok808

def hc810 : HCert := HCert.base LibAOmega6Q5HC20.c810
theorem hok810 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 7, (some 7)⟩, ⟨22, (some 22), 6, none⟩, ⟨28, none, 1, none⟩, ⟨30, none, 1, none⟩] hc810 = true := base_okH LibAOmega6Q5HC20.ok810

def hc812 : HCert := HCert.base LibAOmega6Q5HC20.c812
theorem hok812 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 8, none⟩, ⟨22, (some 22), 6, (some 6)⟩, ⟨28, none, 1, none⟩, ⟨30, none, 1, none⟩] hc812 = true := base_okH LibAOmega6Q5HC20.ok812

def hc814 : HCert := HCert.base LibAOmega6Q5HC20.c814
theorem hok814 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 8, none⟩, ⟨22, (some 22), 7, (some 7)⟩, ⟨28, none, 1, none⟩, ⟨30, none, 1, none⟩] hc814 = true := base_okH LibAOmega6Q5HC20.ok814

def hc816 : HCert := HCert.base LibAOmega6Q5HC20.c816
theorem hok816 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨28, (some 57), 1, none⟩, ⟨30, none, 1, none⟩] hc816 = true := base_okH LibAOmega6Q5HC20.ok816

def hc819 : HCert := HCert.base LibAOmega6Q5HC20.c819
theorem hok819 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨58, none, 1, none⟩, ⟨59, (some 59), 1, none⟩] hc819 = true := base_okH LibAOmega6Q5HC20.ok819

def hc821 : HCert := HCert.base LibAOmega6Q5HC20.c821
theorem hok821 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨58, (some 117), 1, none⟩, ⟨60, none, 1, none⟩] hc821 = true := base_okH LibAOmega6Q5HC20.ok821

def hc824 : HCert := HCert.base LibAOmega6Q5HC20.c824
theorem hok824 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨118, (some 125), 1, none⟩, ⟨119, none, 1, none⟩] hc824 = true := base_okH LibAOmega6Q5HC20.ok824

def hc827 : HCert := HCert.base LibAOmega6Q5HC20.c827
theorem hok827 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨126, none, 1, none⟩, ⟨127, (some 129), 1, none⟩] hc827 = true := base_okH LibAOmega6Q5HC20.ok827

def hc835 : HCert := HCert.base LibAOmega6Q5HC20.c835
theorem hok835 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨126, (some 138), 1, none⟩, ⟨130, none, 1, none⟩] hc835 = true := base_okH LibAOmega6Q5HC20.ok835

def hc838 : HCert := HCert.base LibAOmega6Q5HC20.c838
theorem hok838 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨139, (some 147), 1, none⟩, ⟨140, none, 1, none⟩] hc838 = true := base_okH LibAOmega6Q5HC20.ok838

def hc841 : HCert := HCert.base LibAOmega6Q5HC20.c841
theorem hok841 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨148, (some 150), 1, none⟩, ⟨149, (some 149), 1, none⟩] hc841 = true := base_okH LibAOmega6Q5HC20.ok841

def hc845 : HCert := HCert.base LibAOmega6Q5HC21.c845
theorem hok845 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨148, (some 148), 1, (some 1)⟩, ⟨150, none, 1, none⟩] hc845 = true := base_okH LibAOmega6Q5HC21.ok845

def hc846 : HCert := HCert.base LibAOmega6Q5HC22.c846
theorem hok846 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨148, (some 148), 2, none⟩, ⟨150, none, 1, none⟩] hc846 = true := base_okH LibAOmega6Q5HC22.ok846

def hc847 : HCert := HCert.base LibAOmega6Q5HC22.c847
theorem hok847 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨149, (some 149), 1, none⟩, ⟨150, none, 1, none⟩] hc847 = true := base_okH LibAOmega6Q5HC22.ok847

def hc848 : HCert := HCert.base LibAOmega6Q5HC23.c848
theorem hok848 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨150, (some 150), 1, none⟩, ⟨150, none, 1, none⟩] hc848 = true := base_okH LibAOmega6Q5HC23.ok848

def hc849 : HCert := HCert.base LibAOmega6Q5HC23.c849
theorem hok849 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨151, (some 153), 1, none⟩, ⟨130, none, 1, none⟩] hc849 = true := base_okH LibAOmega6Q5HC23.ok849

def hc850 : HCert := HCert.base LibAOmega6Q5HC23.c850
theorem hok850 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨154, (some 180), 1, none⟩, ⟨130, none, 1, none⟩] hc850 = true := base_okH LibAOmega6Q5HC23.ok850

def hc851 : HCert := HCert.base LibAOmega6Q5HC23.c851
theorem hok851 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨181, (some 188), 1, none⟩, ⟨130, none, 1, none⟩] hc851 = true := base_okH LibAOmega6Q5HC23.ok851

def hc852 : HCert := HCert.base LibAOmega6Q5HC23.c852
theorem hok852 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨189, (some 250), 1, none⟩, ⟨130, none, 1, none⟩] hc852 = true := base_okH LibAOmega6Q5HC23.ok852

def hc853 : HCert := HCert.base LibAOmega6Q5HC23.c853
theorem hok853 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨251, (some 253), 1, none⟩, ⟨130, none, 1, none⟩] hc853 = true := base_okH LibAOmega6Q5HC23.ok853

def hc854 : HCert := HCert.base LibAOmega6Q5HC23.c854
theorem hok854 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨254, none, 1, none⟩, ⟨130, none, 1, none⟩] hc854 = true := base_okH LibAOmega6Q5HC23.ok854

def hc855 : HCert := HCert.base LibAOmega6Q5HC23.c855
theorem hok855 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨22, (some 22), 2, none⟩, ⟨28, none, 1, none⟩, ⟨30, none, 1, none⟩] hc855 = true := base_okH LibAOmega6Q5HC23.ok855

def hc857 : HCert := HCert.base LibAOmega6Q5HC23.c857
theorem hok857 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨23, (some 27), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc857 = true := base_okH LibAOmega6Q5HC23.ok857

def hc859 : HCert := HCert.base LibAOmega6Q5HC23.c859
theorem hok859 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc859 = true := base_okH LibAOmega6Q5HC23.ok859

def hc861 : HCert := HCert.base LibAOmega6Q5HC23.c861
theorem hok861 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨29, (some 29), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc861 = true := base_okH LibAOmega6Q5HC23.ok861

def hc863 : HCert := HCert.base LibAOmega6Q5HC23.c863
theorem hok863 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc863 = true := base_okH LibAOmega6Q5HC23.ok863

def hc865 : HCert := HCert.base LibAOmega6Q5HC23.c865
theorem hok865 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨31, (some 35), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc865 = true := base_okH LibAOmega6Q5HC23.ok865

def hc867 : HCert := HCert.base LibAOmega6Q5HC24.c867
theorem hok867 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc867 = true := base_okH LibAOmega6Q5HC24.ok867

def hc869 : HCert := HCert.base LibAOmega6Q5HC24.c869
theorem hok869 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨37, (some 39), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc869 = true := base_okH LibAOmega6Q5HC24.ok869

def hc871 : HCert := HCert.base LibAOmega6Q5HC24.c871
theorem hok871 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨40, (some 40), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc871 = true := base_okH LibAOmega6Q5HC24.ok871

def hc873 : HCert := HCert.base LibAOmega6Q5HC24.c873
theorem hok873 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨41, (some 41), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc873 = true := base_okH LibAOmega6Q5HC24.ok873

def hc875 : HCert := HCert.base LibAOmega6Q5HC24.c875
theorem hok875 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨42, (some 42), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc875 = true := base_okH LibAOmega6Q5HC24.ok875

def hc877 : HCert := HCert.base LibAOmega6Q5HC24.c877
theorem hok877 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨43, (some 45), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc877 = true := base_okH LibAOmega6Q5HC24.ok877

def hc879 : HCert := HCert.base LibAOmega6Q5HC24.c879
theorem hok879 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨46, (some 46), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc879 = true := base_okH LibAOmega6Q5HC24.ok879

def hc881 : HCert := HCert.base LibAOmega6Q5HC24.c881
theorem hok881 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨47, (some 51), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc881 = true := base_okH LibAOmega6Q5HC24.ok881

def hc883 : HCert := HCert.base LibAOmega6Q5HC24.c883
theorem hok883 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc883 = true := base_okH LibAOmega6Q5HC24.ok883

def hc885 : HCert := HCert.base LibAOmega6Q5HC24.c885
theorem hok885 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨53, (some 57), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc885 = true := base_okH LibAOmega6Q5HC24.ok885

def hc887 : HCert := HCert.base LibAOmega6Q5HC24.c887
theorem hok887 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨58, (some 58), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc887 = true := base_okH LibAOmega6Q5HC24.ok887

def hc889 : HCert := HCert.base LibAOmega6Q5HC24.c889
theorem hok889 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨59, (some 59), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc889 = true := base_okH LibAOmega6Q5HC24.ok889

def hc891 : HCert := HCert.base LibAOmega6Q5HC24.c891
theorem hok891 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc891 = true := base_okH LibAOmega6Q5HC24.ok891

def hc893 : HCert := HCert.base LibAOmega6Q5HC24.c893
theorem hok893 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨61, (some 65), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc893 = true := base_okH LibAOmega6Q5HC24.ok893

def hc895 : HCert := HCert.base LibAOmega6Q5HC24.c895
theorem hok895 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨66, (some 66), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc895 = true := base_okH LibAOmega6Q5HC24.ok895

def hc897 : HCert := HCert.base LibAOmega6Q5HC24.c897
theorem hok897 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨67, (some 69), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc897 = true := base_okH LibAOmega6Q5HC24.ok897

def hc899 : HCert := HCert.base LibAOmega6Q5HC24.c899
theorem hok899 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨70, (some 70), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc899 = true := base_okH LibAOmega6Q5HC24.ok899

def hc901 : HCert := HCert.base LibAOmega6Q5HC24.c901
theorem hok901 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨71, (some 71), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc901 = true := base_okH LibAOmega6Q5HC24.ok901

def hc903 : HCert := HCert.base LibAOmega6Q5HC24.c903
theorem hok903 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc903 = true := base_okH LibAOmega6Q5HC24.ok903

def hc905 : HCert := HCert.base LibAOmega6Q5HC24.c905
theorem hok905 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨73, (some 77), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc905 = true := base_okH LibAOmega6Q5HC24.ok905

def hc907 : HCert := HCert.base LibAOmega6Q5HC24.c907
theorem hok907 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨78, (some 78), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc907 = true := base_okH LibAOmega6Q5HC24.ok907

def hc909 : HCert := HCert.base LibAOmega6Q5HC24.c909
theorem hok909 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨79, (some 81), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc909 = true := base_okH LibAOmega6Q5HC24.ok909

def hc911 : HCert := HCert.base LibAOmega6Q5HC24.c911
theorem hok911 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨82, (some 82), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc911 = true := base_okH LibAOmega6Q5HC24.ok911

def hc913 : HCert := HCert.base LibAOmega6Q5HC24.c913
theorem hok913 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨83, (some 87), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc913 = true := base_okH LibAOmega6Q5HC24.ok913

def hc915 : HCert := HCert.base LibAOmega6Q5HC24.c915
theorem hok915 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨88, (some 88), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc915 = true := base_okH LibAOmega6Q5HC24.ok915

def hc917 : HCert := HCert.base LibAOmega6Q5HC24.c917
theorem hok917 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨89, (some 95), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc917 = true := base_okH LibAOmega6Q5HC24.ok917

def hc923 : HCert := HCert.base LibAOmega6Q5HC24.c923
theorem hok923 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨97, (some 99), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc923 = true := base_okH LibAOmega6Q5HC24.ok923

def hc929 : HCert := HCert.base LibAOmega6Q5HC24.c929
theorem hok929 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨101, (some 101), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc929 = true := base_okH LibAOmega6Q5HC24.ok929

def hc935 : HCert := HCert.base LibAOmega6Q5HC24.c935
theorem hok935 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨103, (some 105), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc935 = true := base_okH LibAOmega6Q5HC24.ok935

def hc941 : HCert := HCert.base LibAOmega6Q5HC24.c941
theorem hok941 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨107, (some 107), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc941 = true := base_okH LibAOmega6Q5HC24.ok941

def hc947 : HCert := HCert.base LibAOmega6Q5HC24.c947
theorem hok947 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨109, (some 111), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc947 = true := base_okH LibAOmega6Q5HC24.ok947

def hc953 : HCert := HCert.base LibAOmega6Q5HC24.c953
theorem hok953 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨113, (some 125), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc953 = true := base_okH LibAOmega6Q5HC24.ok953

def hc959 : HCert := HCert.base LibAOmega6Q5HC24.c959
theorem hok959 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨127, (some 129), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc959 = true := base_okH LibAOmega6Q5HC24.ok959

def hc965 : HCert := HCert.base LibAOmega6Q5HC24.c965
theorem hok965 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨131, (some 135), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc965 = true := base_okH LibAOmega6Q5HC24.ok965

def hc971 : HCert := HCert.base LibAOmega6Q5HC24.c971
theorem hok971 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨137, (some 137), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc971 = true := base_okH LibAOmega6Q5HC24.ok971

def hc977 : HCert := HCert.base LibAOmega6Q5HC24.c977
theorem hok977 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨139, (some 147), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc977 = true := base_okH LibAOmega6Q5HC24.ok977

def hc983 : HCert := HCert.base LibAOmega6Q5HC24.c983
theorem hok983 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨149, (some 149), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc983 = true := base_okH LibAOmega6Q5HC24.ok983

def hc989 : HCert := HCert.base LibAOmega6Q5HC24.c989
theorem hok989 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨151, (some 155), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc989 = true := base_okH LibAOmega6Q5HC24.ok989

def hc994 : HCert := HCert.base LibAOmega6Q5HC24.c994
theorem hok994 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨156, (some 156), 1, none⟩, ⟨157, (some 161), 1, none⟩, ⟨158, none, 1, none⟩] hc994 = true := base_okH LibAOmega6Q5HC24.ok994

def hc997 : HCert := HCert.base LibAOmega6Q5HC24.c997
theorem hok997 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨156, (some 156), 1, none⟩, ⟨162, none, 1, none⟩, ⟨163, (some 165), 1, none⟩] hc997 = true := base_okH LibAOmega6Q5HC24.ok997

def hc999 : HCert := HCert.base LibAOmega6Q5HC24.c999
theorem hok999 : checkH holes [⟨2, (some 2), 1, (some 1)⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨156, (some 156), 1, none⟩, ⟨162, none, 1, none⟩, ⟨166, none, 1, none⟩] hc999 = true := base_okH LibAOmega6Q5HC24.ok999

def hc1001 : HCert := HCert.base LibAOmega6Q5HC24.c1001
theorem hok1001 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, (some 1)⟩, ⟨156, (some 156), 1, none⟩, ⟨162, none, 1, none⟩, ⟨166, none, 1, none⟩] hc1001 = true := base_okH LibAOmega6Q5HC24.ok1001

def hc1003 : HCert := HCert.base LibAOmega6Q5HC24.c1003
theorem hok1003 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 2, none⟩, ⟨156, (some 156), 1, none⟩, ⟨162, none, 1, none⟩, ⟨166, none, 1, none⟩] hc1003 = true := base_okH LibAOmega6Q5HC24.ok1003

def hc1005 : HCert := HCert.base LibAOmega6Q5HC24.c1005
theorem hok1005 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨156, (some 156), 1, (some 1)⟩, ⟨162, none, 1, none⟩, ⟨166, none, 1, none⟩] hc1005 = true := base_okH LibAOmega6Q5HC24.ok1005

def hc1007 : HCert := HCert.base LibAOmega6Q5HC24.c1007
theorem hok1007 : checkH holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨156, (some 156), 2, none⟩, ⟨162, none, 1, none⟩, ⟨166, none, 1, none⟩] hc1007 = true := base_okH LibAOmega6Q5HC24.ok1007

def hc1009 : HCert := HCert.base LibAOmega6Q5HC24.c1009
theorem hok1009 : checkH holes [⟨2, (some 2), 3, (some 3)⟩, ⟨4, (some 4), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨156, (some 156), 2, none⟩, ⟨162, none, 1, none⟩, ⟨166, none, 1, none⟩] hc1009 = true := base_okH LibAOmega6Q5HC24.ok1009

def hc1011 : HCert := HCert.base LibAOmega6Q5HC24.c1011
theorem hok1011 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨18, (some 18), 2, none⟩, ⟨156, (some 156), 2, none⟩, ⟨162, none, 1, none⟩, ⟨166, none, 1, none⟩] hc1011 = true := base_okH LibAOmega6Q5HC24.ok1011

def hc1013 : HCert := HCert.base LibAOmega6Q5HC24.c1013
theorem hok1013 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 3, (some 3)⟩, ⟨18, (some 18), 2, none⟩, ⟨156, (some 156), 2, none⟩, ⟨162, none, 1, none⟩, ⟨166, none, 1, none⟩] hc1013 = true := base_okH LibAOmega6Q5HC24.ok1013

def hc1015 : HCert := HCert.base LibAOmega6Q5HC24.c1015
theorem hok1015 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 2, (some 2)⟩, ⟨156, (some 156), 2, none⟩, ⟨162, none, 1, none⟩, ⟨166, none, 1, none⟩] hc1015 = true := base_okH LibAOmega6Q5HC24.ok1015

def hc1017 : HCert := HCert.base LibAOmega6Q5HC24.c1017
theorem hok1017 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 3, (some 3)⟩, ⟨156, (some 156), 2, none⟩, ⟨162, none, 1, none⟩, ⟨166, none, 1, none⟩] hc1017 = true := base_okH LibAOmega6Q5HC24.ok1017

def hc1019 : HCert := HCert.base LibAOmega6Q5HC24.c1019
theorem hok1019 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨156, (some 156), 2, (some 2)⟩, ⟨162, none, 1, none⟩, ⟨166, none, 1, none⟩] hc1019 = true := base_okH LibAOmega6Q5HC24.ok1019

def hc1021 : HCert := HCert.base LibAOmega6Q5HC24.c1021
theorem hok1021 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨156, (some 156), 3, (some 3)⟩, ⟨162, none, 1, none⟩, ⟨166, none, 1, none⟩] hc1021 = true := base_okH LibAOmega6Q5HC24.ok1021

def hc1023 : HCert := HCert.base LibAOmega6Q5HC24.c1023
theorem hok1023 : checkH holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨156, (some 156), 4, none⟩, ⟨162, none, 1, none⟩, ⟨166, none, 1, none⟩] hc1023 = true := base_okH LibAOmega6Q5HC24.ok1023

def hc1025 : HCert := HCert.base LibAOmega6Q5HC24.c1025
theorem hok1025 : checkH holes [⟨2, (some 2), 5, (some 5)⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨156, (some 156), 4, none⟩, ⟨162, none, 1, none⟩, ⟨166, none, 1, none⟩] hc1025 = true := base_okH LibAOmega6Q5HC24.ok1025

def hc1027 : HCert := HCert.base LibAOmega6Q5HC24.c1027
theorem hok1027 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 4, (some 4)⟩, ⟨18, (some 18), 4, none⟩, ⟨156, (some 156), 4, none⟩, ⟨162, none, 1, none⟩, ⟨166, none, 1, none⟩] hc1027 = true := base_okH LibAOmega6Q5HC24.ok1027

def hc1029 : HCert := HCert.base LibAOmega6Q5HC24.c1029
theorem hok1029 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 4, (some 4)⟩, ⟨156, (some 156), 4, none⟩, ⟨162, none, 1, none⟩, ⟨166, none, 1, none⟩] hc1029 = true := base_okH LibAOmega6Q5HC24.ok1029

def hc1031 : HCert := HCert.base LibAOmega6Q5HC24.c1031
theorem hok1031 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 5, (some 5)⟩, ⟨156, (some 156), 4, none⟩, ⟨162, none, 1, none⟩, ⟨166, none, 1, none⟩] hc1031 = true := base_okH LibAOmega6Q5HC24.ok1031

def hc1033 : HCert := HCert.base LibAOmega6Q5HC24.c1033
theorem hok1033 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨156, (some 156), 4, (some 4)⟩, ⟨162, none, 1, none⟩, ⟨166, none, 1, none⟩] hc1033 = true := base_okH LibAOmega6Q5HC24.ok1033

def hc1035 : HCert := HCert.base LibAOmega6Q5HC24.c1035
theorem hok1035 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, (some 5)⟩, ⟨18, (some 18), 6, none⟩, ⟨156, (some 156), 5, none⟩, ⟨162, none, 1, none⟩, ⟨166, none, 1, none⟩] hc1035 = true := base_okH LibAOmega6Q5HC24.ok1035

def hc1037 : HCert := HCert.base LibAOmega6Q5HC24.c1037
theorem hok1037 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨156, (some 156), 5, (some 5)⟩, ⟨162, none, 1, none⟩, ⟨166, none, 1, none⟩] hc1037 = true := base_okH LibAOmega6Q5HC24.ok1037

def hc1039 : HCert := HCert.base LibAOmega6Q5HC24.c1039
theorem hok1039 : checkH holes [⟨2, (some 2), 6, (some 6)⟩, ⟨4, (some 4), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨156, (some 156), 6, none⟩, ⟨162, none, 1, none⟩, ⟨166, none, 1, none⟩] hc1039 = true := base_okH LibAOmega6Q5HC24.ok1039

def hc1041 : HCert := HCert.base LibAOmega6Q5HC24.c1041
theorem hok1041 : checkH holes [⟨2, (some 2), 7, (some 7)⟩, ⟨4, (some 4), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨156, (some 156), 6, none⟩, ⟨162, none, 1, none⟩, ⟨166, none, 1, none⟩] hc1041 = true := base_okH LibAOmega6Q5HC24.ok1041

def hc1043 : HCert := HCert.base LibAOmega6Q5HC24.c1043
theorem hok1043 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 6, (some 6)⟩, ⟨18, (some 18), 6, none⟩, ⟨156, (some 156), 6, none⟩, ⟨162, none, 1, none⟩, ⟨166, none, 1, none⟩] hc1043 = true := base_okH LibAOmega6Q5HC24.ok1043

def hc1045 : HCert := HCert.base LibAOmega6Q5HC24.c1045
theorem hok1045 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 7, (some 7)⟩, ⟨18, (some 18), 6, none⟩, ⟨156, (some 156), 6, none⟩, ⟨162, none, 1, none⟩, ⟨166, none, 1, none⟩] hc1045 = true := base_okH LibAOmega6Q5HC24.ok1045

def hc1047 : HCert := HCert.base LibAOmega6Q5HC24.c1047
theorem hok1047 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 6, (some 6)⟩, ⟨156, (some 156), 6, none⟩, ⟨162, none, 1, none⟩, ⟨166, none, 1, none⟩] hc1047 = true := base_okH LibAOmega6Q5HC24.ok1047

def hc1049 : HCert := HCert.base LibAOmega6Q5HC24.c1049
theorem hok1049 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 7, (some 7)⟩, ⟨156, (some 156), 6, none⟩, ⟨162, none, 1, none⟩, ⟨166, none, 1, none⟩] hc1049 = true := base_okH LibAOmega6Q5HC24.ok1049

def hc1051 : HCert := HCert.base LibAOmega6Q5HC24.c1051
theorem hok1051 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨156, (some 156), 6, (some 6)⟩, ⟨162, none, 1, none⟩, ⟨166, none, 1, none⟩] hc1051 = true := base_okH LibAOmega6Q5HC24.ok1051

def hc1053 : HCert := HCert.base LibAOmega6Q5HC24.c1053
theorem hok1053 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨156, (some 156), 7, (some 7)⟩, ⟨162, none, 1, none⟩, ⟨166, none, 1, none⟩] hc1053 = true := base_okH LibAOmega6Q5HC24.ok1053

def hc1057 : HCert := HCert.base LibAOmega6Q5HC24.c1057
theorem hok1057 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨156, (some 156), 8, none⟩, ⟨162, (some 239), 1, none⟩, ⟨166, none, 1, none⟩] hc1057 = true := base_okH LibAOmega6Q5HC24.ok1057

def hc1060 : HCert := HCert.base LibAOmega6Q5HC24.c1060
theorem hok1060 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨156, (some 156), 8, none⟩, ⟨240, (some 316), 1, none⟩, ⟨241, (some 249), 1, none⟩] hc1060 = true := base_okH LibAOmega6Q5HC24.ok1060

def hc1066 : HCert := HCert.base LibAOmega6Q5HC24.c1066
theorem hok1066 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨156, (some 156), 8, none⟩, ⟨240, (some 248), 1, none⟩, ⟨250, none, 1, none⟩] hc1066 = true := base_okH LibAOmega6Q5HC24.ok1066

def hc1068 : HCert := HCert.base LibAOmega6Q5HC24.c1068
theorem hok1068 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨156, (some 156), 8, none⟩, ⟨249, (some 249), 1, none⟩, ⟨250, none, 1, none⟩] hc1068 = true := base_okH LibAOmega6Q5HC24.ok1068

def hc1071 : HCert := HCert.base LibAOmega6Q5HC24.c1071
theorem hok1071 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨156, (some 156), 8, none⟩, ⟨250, (some 256), 1, none⟩, ⟨251, (some 255), 1, none⟩] hc1071 = true := base_okH LibAOmega6Q5HC24.ok1071

def hc1075 : HCert := HCert.base LibAOmega6Q5HC24.c1075
theorem hok1075 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨156, (some 156), 8, none⟩, ⟨250, (some 250), 1, (some 1)⟩, ⟨256, none, 1, none⟩] hc1075 = true := base_okH LibAOmega6Q5HC24.ok1075

def hc1077 : HCert := HCert.base LibAOmega6Q5HC24.c1077
theorem hok1077 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨156, (some 156), 8, none⟩, ⟨250, (some 250), 2, (some 2)⟩, ⟨256, none, 1, none⟩] hc1077 = true := base_okH LibAOmega6Q5HC24.ok1077

def hc1079 : HCert := HCert.base LibAOmega6Q5HC24.c1079
theorem hok1079 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨156, (some 156), 8, none⟩, ⟨250, (some 250), 3, (some 3)⟩, ⟨256, none, 1, none⟩] hc1079 = true := base_okH LibAOmega6Q5HC24.ok1079

def hc1081 : HCert := HCert.base LibAOmega6Q5HC24.c1081
theorem hok1081 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨156, (some 156), 8, none⟩, ⟨250, (some 250), 4, (some 4)⟩, ⟨256, none, 1, none⟩] hc1081 = true := base_okH LibAOmega6Q5HC24.ok1081

def hc1083 : HCert := HCert.base LibAOmega6Q5HC24.c1083
theorem hok1083 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨156, (some 156), 8, none⟩, ⟨250, (some 250), 5, (some 5)⟩, ⟨256, none, 1, none⟩] hc1083 = true := base_okH LibAOmega6Q5HC24.ok1083

def hc1085 : HCert := HCert.base LibAOmega6Q5HC24.c1085
theorem hok1085 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨156, (some 156), 8, none⟩, ⟨250, (some 250), 6, (some 6)⟩, ⟨256, none, 1, none⟩] hc1085 = true := base_okH LibAOmega6Q5HC24.ok1085

def hc1086 : HCert := HCert.base LibAOmega6Q5HC25.c1086
theorem hok1086 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨156, (some 156), 8, none⟩, ⟨250, (some 250), 7, none⟩, ⟨256, none, 1, none⟩] hc1086 = true := base_okH LibAOmega6Q5HC25.ok1086

def hc1087 : HCert := HCert.base LibAOmega6Q5HC25.c1087
theorem hok1087 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨156, (some 156), 8, none⟩, ⟨251, (some 253), 1, none⟩, ⟨256, none, 1, none⟩] hc1087 = true := base_okH LibAOmega6Q5HC25.ok1087

def hc1088 : HCert := HCert.base LibAOmega6Q5HC25.c1088
theorem hok1088 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨156, (some 156), 8, none⟩, ⟨254, (some 256), 1, none⟩, ⟨256, none, 1, none⟩] hc1088 = true := base_okH LibAOmega6Q5HC25.ok1088

def hc1089 : HCert := HCert.base LibAOmega6Q5HC25.c1089
theorem hok1089 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨156, (some 156), 8, none⟩, ⟨257, (some 258), 1, none⟩, ⟨250, none, 1, none⟩] hc1089 = true := base_okH LibAOmega6Q5HC25.ok1089

def hc1090 : HCert := HCert.base LibAOmega6Q5HC26.c1090
theorem hok1090 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨156, (some 156), 8, none⟩, ⟨259, (some 276), 1, none⟩, ⟨250, none, 1, none⟩] hc1090 = true := base_okH LibAOmega6Q5HC26.ok1090

def hc1091 : HCert := HCert.base LibAOmega6Q5HC26.c1091
theorem hok1091 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨156, (some 156), 8, none⟩, ⟨277, (some 278), 1, none⟩, ⟨250, none, 1, none⟩] hc1091 = true := base_okH LibAOmega6Q5HC26.ok1091

def hc1092 : HCert := HCert.base LibAOmega6Q5HC26.c1092
theorem hok1092 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨156, (some 156), 8, none⟩, ⟨279, (some 316), 1, none⟩, ⟨250, none, 1, none⟩] hc1092 = true := base_okH LibAOmega6Q5HC26.ok1092

def hc1093 : HCert := HCert.base LibAOmega6Q5HC26.c1093
theorem hok1093 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨156, (some 156), 8, none⟩, ⟨317, (some 325), 1, none⟩, ⟨166, none, 1, none⟩] hc1093 = true := base_okH LibAOmega6Q5HC26.ok1093

def hc1094 : HCert := HCert.base LibAOmega6Q5HC26.c1094
theorem hok1094 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨156, (some 156), 8, none⟩, ⟨326, none, 1, none⟩, ⟨166, none, 1, none⟩] hc1094 = true := base_okH LibAOmega6Q5HC26.ok1094

def hc1096 : HCert := HCert.base LibAOmega6Q5HC26.c1096
theorem hok1096 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨157, (some 161), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc1096 = true := base_okH LibAOmega6Q5HC26.ok1096

def hc1102 : HCert := HCert.base LibAOmega6Q5HC26.c1102
theorem hok1102 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨163, (some 165), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc1102 = true := base_okH LibAOmega6Q5HC26.ok1102

def hc1108 : HCert := HCert.base LibAOmega6Q5HC26.c1108
theorem hok1108 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨167, (some 171), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc1108 = true := base_okH LibAOmega6Q5HC26.ok1108

def hc1113 : HCert := HCert.base LibAOmega6Q5HC26.c1113
theorem hok1113 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨173, (some 177), 1, none⟩, ⟨174, none, 1, none⟩] hc1113 = true := base_okH LibAOmega6Q5HC26.ok1113

def hc1116 : HCert := HCert.base LibAOmega6Q5HC26.c1116
theorem hok1116 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨178, none, 1, none⟩, ⟨179, (some 179), 1, none⟩] hc1116 = true := base_okH LibAOmega6Q5HC26.ok1116

def hc1118 : HCert := HCert.base LibAOmega6Q5HC26.c1118
theorem hok1118 : checkH holes [⟨2, (some 2), 1, (some 1)⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨178, none, 1, none⟩, ⟨180, none, 1, none⟩] hc1118 = true := base_okH LibAOmega6Q5HC26.ok1118

def hc1120 : HCert := HCert.base LibAOmega6Q5HC26.c1120
theorem hok1120 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, (some 1)⟩, ⟨172, (some 172), 1, none⟩, ⟨178, none, 1, none⟩, ⟨180, none, 1, none⟩] hc1120 = true := base_okH LibAOmega6Q5HC26.ok1120

def hc1122 : HCert := HCert.base LibAOmega6Q5HC26.c1122
theorem hok1122 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 2, none⟩, ⟨172, (some 172), 1, none⟩, ⟨178, none, 1, none⟩, ⟨180, none, 1, none⟩] hc1122 = true := base_okH LibAOmega6Q5HC26.ok1122

def hc1124 : HCert := HCert.base LibAOmega6Q5HC26.c1124
theorem hok1124 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨172, (some 172), 1, (some 1)⟩, ⟨178, none, 1, none⟩, ⟨180, none, 1, none⟩] hc1124 = true := base_okH LibAOmega6Q5HC26.ok1124

def hc1126 : HCert := HCert.base LibAOmega6Q5HC26.c1126
theorem hok1126 : checkH holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨172, (some 172), 2, none⟩, ⟨178, none, 1, none⟩, ⟨180, none, 1, none⟩] hc1126 = true := base_okH LibAOmega6Q5HC26.ok1126

def hc1128 : HCert := HCert.base LibAOmega6Q5HC26.c1128
theorem hok1128 : checkH holes [⟨2, (some 2), 3, (some 3)⟩, ⟨4, (some 4), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨172, (some 172), 2, none⟩, ⟨178, none, 1, none⟩, ⟨180, none, 1, none⟩] hc1128 = true := base_okH LibAOmega6Q5HC26.ok1128

def hc1130 : HCert := HCert.base LibAOmega6Q5HC26.c1130
theorem hok1130 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨18, (some 18), 2, none⟩, ⟨172, (some 172), 2, none⟩, ⟨178, none, 1, none⟩, ⟨180, none, 1, none⟩] hc1130 = true := base_okH LibAOmega6Q5HC26.ok1130

def hc1132 : HCert := HCert.base LibAOmega6Q5HC26.c1132
theorem hok1132 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 3, (some 3)⟩, ⟨18, (some 18), 2, none⟩, ⟨172, (some 172), 2, none⟩, ⟨178, none, 1, none⟩, ⟨180, none, 1, none⟩] hc1132 = true := base_okH LibAOmega6Q5HC26.ok1132

def hc1134 : HCert := HCert.base LibAOmega6Q5HC26.c1134
theorem hok1134 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 2, (some 2)⟩, ⟨172, (some 172), 2, none⟩, ⟨178, none, 1, none⟩, ⟨180, none, 1, none⟩] hc1134 = true := base_okH LibAOmega6Q5HC26.ok1134

def hc1136 : HCert := HCert.base LibAOmega6Q5HC26.c1136
theorem hok1136 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 3, (some 3)⟩, ⟨172, (some 172), 2, none⟩, ⟨178, none, 1, none⟩, ⟨180, none, 1, none⟩] hc1136 = true := base_okH LibAOmega6Q5HC26.ok1136

def hc1138 : HCert := HCert.base LibAOmega6Q5HC26.c1138
theorem hok1138 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨172, (some 172), 2, (some 2)⟩, ⟨178, none, 1, none⟩, ⟨180, none, 1, none⟩] hc1138 = true := base_okH LibAOmega6Q5HC26.ok1138

def hc1140 : HCert := HCert.base LibAOmega6Q5HC26.c1140
theorem hok1140 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨172, (some 172), 3, (some 3)⟩, ⟨178, none, 1, none⟩, ⟨180, none, 1, none⟩] hc1140 = true := base_okH LibAOmega6Q5HC26.ok1140

def hc1142 : HCert := HCert.base LibAOmega6Q5HC26.c1142
theorem hok1142 : checkH holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨172, (some 172), 4, none⟩, ⟨178, none, 1, none⟩, ⟨180, none, 1, none⟩] hc1142 = true := base_okH LibAOmega6Q5HC26.ok1142

def hc1144 : HCert := HCert.base LibAOmega6Q5HC26.c1144
theorem hok1144 : checkH holes [⟨2, (some 2), 5, (some 5)⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨172, (some 172), 4, none⟩, ⟨178, none, 1, none⟩, ⟨180, none, 1, none⟩] hc1144 = true := base_okH LibAOmega6Q5HC26.ok1144

def hc1146 : HCert := HCert.base LibAOmega6Q5HC26.c1146
theorem hok1146 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 4, (some 4)⟩, ⟨18, (some 18), 4, none⟩, ⟨172, (some 172), 4, none⟩, ⟨178, none, 1, none⟩, ⟨180, none, 1, none⟩] hc1146 = true := base_okH LibAOmega6Q5HC26.ok1146

def hc1148 : HCert := HCert.base LibAOmega6Q5HC26.c1148
theorem hok1148 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 4, (some 4)⟩, ⟨172, (some 172), 4, none⟩, ⟨178, none, 1, none⟩, ⟨180, none, 1, none⟩] hc1148 = true := base_okH LibAOmega6Q5HC26.ok1148

def hc1150 : HCert := HCert.base LibAOmega6Q5HC26.c1150
theorem hok1150 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 5, (some 5)⟩, ⟨172, (some 172), 4, none⟩, ⟨178, none, 1, none⟩, ⟨180, none, 1, none⟩] hc1150 = true := base_okH LibAOmega6Q5HC26.ok1150

def hc1152 : HCert := HCert.base LibAOmega6Q5HC26.c1152
theorem hok1152 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨172, (some 172), 4, (some 4)⟩, ⟨178, none, 1, none⟩, ⟨180, none, 1, none⟩] hc1152 = true := base_okH LibAOmega6Q5HC26.ok1152

def hc1154 : HCert := HCert.base LibAOmega6Q5HC26.c1154
theorem hok1154 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, (some 5)⟩, ⟨18, (some 18), 6, none⟩, ⟨172, (some 172), 5, none⟩, ⟨178, none, 1, none⟩, ⟨180, none, 1, none⟩] hc1154 = true := base_okH LibAOmega6Q5HC26.ok1154

def hc1156 : HCert := HCert.base LibAOmega6Q5HC26.c1156
theorem hok1156 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨172, (some 172), 5, (some 5)⟩, ⟨178, none, 1, none⟩, ⟨180, none, 1, none⟩] hc1156 = true := base_okH LibAOmega6Q5HC26.ok1156

def hc1158 : HCert := HCert.base LibAOmega6Q5HC26.c1158
theorem hok1158 : checkH holes [⟨2, (some 2), 6, (some 6)⟩, ⟨4, (some 4), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨172, (some 172), 6, none⟩, ⟨178, none, 1, none⟩, ⟨180, none, 1, none⟩] hc1158 = true := base_okH LibAOmega6Q5HC26.ok1158

def hc1160 : HCert := HCert.base LibAOmega6Q5HC26.c1160
theorem hok1160 : checkH holes [⟨2, (some 2), 7, (some 7)⟩, ⟨4, (some 4), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨172, (some 172), 6, none⟩, ⟨178, none, 1, none⟩, ⟨180, none, 1, none⟩] hc1160 = true := base_okH LibAOmega6Q5HC26.ok1160

def hc1162 : HCert := HCert.base LibAOmega6Q5HC26.c1162
theorem hok1162 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 6, (some 6)⟩, ⟨18, (some 18), 6, none⟩, ⟨172, (some 172), 6, none⟩, ⟨178, none, 1, none⟩, ⟨180, none, 1, none⟩] hc1162 = true := base_okH LibAOmega6Q5HC26.ok1162

def hc1164 : HCert := HCert.base LibAOmega6Q5HC26.c1164
theorem hok1164 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 7, (some 7)⟩, ⟨18, (some 18), 6, none⟩, ⟨172, (some 172), 6, none⟩, ⟨178, none, 1, none⟩, ⟨180, none, 1, none⟩] hc1164 = true := base_okH LibAOmega6Q5HC26.ok1164

def hc1166 : HCert := HCert.base LibAOmega6Q5HC26.c1166
theorem hok1166 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 6, (some 6)⟩, ⟨172, (some 172), 6, none⟩, ⟨178, none, 1, none⟩, ⟨180, none, 1, none⟩] hc1166 = true := base_okH LibAOmega6Q5HC26.ok1166

def hc1168 : HCert := HCert.base LibAOmega6Q5HC26.c1168
theorem hok1168 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 7, (some 7)⟩, ⟨172, (some 172), 6, none⟩, ⟨178, none, 1, none⟩, ⟨180, none, 1, none⟩] hc1168 = true := base_okH LibAOmega6Q5HC26.ok1168

def hc1170 : HCert := HCert.base LibAOmega6Q5HC27.c1170
theorem hok1170 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨172, (some 172), 6, (some 6)⟩, ⟨178, none, 1, none⟩, ⟨180, none, 1, none⟩] hc1170 = true := base_okH LibAOmega6Q5HC27.ok1170

def hc1171 : HCert := HCert.base LibAOmega6Q5HC28.c1171
theorem hok1171 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨172, (some 172), 7, none⟩, ⟨178, none, 1, none⟩, ⟨180, none, 1, none⟩] hc1171 = true := base_okH LibAOmega6Q5HC28.ok1171

def hc1173 : HCert := HCert.base LibAOmega6Q5HC28.c1173
theorem hok1173 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨173, (some 177), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc1173 = true := base_okH LibAOmega6Q5HC28.ok1173

def hc1175 : HCert := HCert.base LibAOmega6Q5HC29.c1175
theorem hok1175 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨178, (some 178), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc1175 = true := base_okH LibAOmega6Q5HC29.ok1175

def hc1177 : HCert := HCert.base LibAOmega6Q5HC29.c1177
theorem hok1177 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨179, (some 179), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc1177 = true := base_okH LibAOmega6Q5HC29.ok1177

def hc1179 : HCert := HCert.base LibAOmega6Q5HC30.c1179
theorem hok1179 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨180, (some 180), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc1179 = true := base_okH LibAOmega6Q5HC30.ok1179

def hc1181 : HCert := HCert.base LibAOmega6Q5HC30.c1181
theorem hok1181 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨181, (some 189), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc1181 = true := base_okH LibAOmega6Q5HC30.ok1181

def hc1187 : HCert := HCert.base LibAOmega6Q5HC30.c1187
theorem hok1187 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨191, (some 191), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc1187 = true := base_okH LibAOmega6Q5HC30.ok1187

def hc1192 : HCert := HCert.base LibAOmega6Q5HC30.c1192
theorem hok1192 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨192, (some 192), 1, none⟩, ⟨193, (some 195), 1, none⟩, ⟨194, none, 1, none⟩] hc1192 = true := base_okH LibAOmega6Q5HC30.ok1192

def hc1195 : HCert := HCert.base LibAOmega6Q5HC30.c1195
theorem hok1195 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨192, (some 192), 1, none⟩, ⟨196, none, 1, none⟩, ⟨197, (some 197), 1, none⟩] hc1195 = true := base_okH LibAOmega6Q5HC30.ok1195

def hc1197 : HCert := HCert.base LibAOmega6Q5HC30.c1197
theorem hok1197 : checkH holes [⟨2, (some 2), 1, (some 1)⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨192, (some 192), 1, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] hc1197 = true := base_okH LibAOmega6Q5HC30.ok1197

def hc1199 : HCert := HCert.base LibAOmega6Q5HC30.c1199
theorem hok1199 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, (some 1)⟩, ⟨192, (some 192), 1, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] hc1199 = true := base_okH LibAOmega6Q5HC30.ok1199

def hc1201 : HCert := HCert.base LibAOmega6Q5HC30.c1201
theorem hok1201 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 2, none⟩, ⟨192, (some 192), 1, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] hc1201 = true := base_okH LibAOmega6Q5HC30.ok1201

def hc1203 : HCert := HCert.base LibAOmega6Q5HC30.c1203
theorem hok1203 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨192, (some 192), 1, (some 1)⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] hc1203 = true := base_okH LibAOmega6Q5HC30.ok1203

def hc1205 : HCert := HCert.base LibAOmega6Q5HC30.c1205
theorem hok1205 : checkH holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨192, (some 192), 2, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] hc1205 = true := base_okH LibAOmega6Q5HC30.ok1205

def hc1207 : HCert := HCert.base LibAOmega6Q5HC30.c1207
theorem hok1207 : checkH holes [⟨2, (some 2), 3, (some 3)⟩, ⟨4, (some 4), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨192, (some 192), 2, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] hc1207 = true := base_okH LibAOmega6Q5HC30.ok1207

def hc1209 : HCert := HCert.base LibAOmega6Q5HC30.c1209
theorem hok1209 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨18, (some 18), 2, none⟩, ⟨192, (some 192), 2, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] hc1209 = true := base_okH LibAOmega6Q5HC30.ok1209

def hc1211 : HCert := HCert.base LibAOmega6Q5HC30.c1211
theorem hok1211 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 3, (some 3)⟩, ⟨18, (some 18), 2, none⟩, ⟨192, (some 192), 2, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] hc1211 = true := base_okH LibAOmega6Q5HC30.ok1211

def hc1213 : HCert := HCert.base LibAOmega6Q5HC30.c1213
theorem hok1213 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 2, (some 2)⟩, ⟨192, (some 192), 2, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] hc1213 = true := base_okH LibAOmega6Q5HC30.ok1213

def hc1215 : HCert := HCert.base LibAOmega6Q5HC30.c1215
theorem hok1215 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 3, (some 3)⟩, ⟨192, (some 192), 2, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] hc1215 = true := base_okH LibAOmega6Q5HC30.ok1215

def hc1217 : HCert := HCert.base LibAOmega6Q5HC30.c1217
theorem hok1217 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨192, (some 192), 2, (some 2)⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] hc1217 = true := base_okH LibAOmega6Q5HC30.ok1217

def hc1219 : HCert := HCert.base LibAOmega6Q5HC30.c1219
theorem hok1219 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨192, (some 192), 3, (some 3)⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] hc1219 = true := base_okH LibAOmega6Q5HC30.ok1219

def hc1221 : HCert := HCert.base LibAOmega6Q5HC30.c1221
theorem hok1221 : checkH holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨192, (some 192), 4, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] hc1221 = true := base_okH LibAOmega6Q5HC30.ok1221

def hc1223 : HCert := HCert.base LibAOmega6Q5HC30.c1223
theorem hok1223 : checkH holes [⟨2, (some 2), 5, (some 5)⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨192, (some 192), 4, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] hc1223 = true := base_okH LibAOmega6Q5HC30.ok1223

def hc1225 : HCert := HCert.base LibAOmega6Q5HC30.c1225
theorem hok1225 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 4, (some 4)⟩, ⟨18, (some 18), 4, none⟩, ⟨192, (some 192), 4, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] hc1225 = true := base_okH LibAOmega6Q5HC30.ok1225

def hc1227 : HCert := HCert.base LibAOmega6Q5HC30.c1227
theorem hok1227 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 4, (some 4)⟩, ⟨192, (some 192), 4, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] hc1227 = true := base_okH LibAOmega6Q5HC30.ok1227

def hc1229 : HCert := HCert.base LibAOmega6Q5HC30.c1229
theorem hok1229 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 5, (some 5)⟩, ⟨192, (some 192), 4, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] hc1229 = true := base_okH LibAOmega6Q5HC30.ok1229

def hc1231 : HCert := HCert.base LibAOmega6Q5HC31.c1231
theorem hok1231 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨192, (some 192), 4, (some 4)⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] hc1231 = true := base_okH LibAOmega6Q5HC31.ok1231

def hc1232 : HCert := HCert.base LibAOmega6Q5HC32.c1232
theorem hok1232 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨192, (some 192), 5, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] hc1232 = true := base_okH LibAOmega6Q5HC32.ok1232

def hc1234 : HCert := HCert.base LibAOmega6Q5HC32.c1234
theorem hok1234 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨193, (some 195), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc1234 = true := base_okH LibAOmega6Q5HC32.ok1234

def hc1236 : HCert := HCert.base LibAOmega6Q5HC32.c1236
theorem hok1236 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨196, (some 196), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc1236 = true := base_okH LibAOmega6Q5HC32.ok1236

def hc1238 : HCert := HCert.base LibAOmega6Q5HC32.c1238
theorem hok1238 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨197, (some 197), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc1238 = true := base_okH LibAOmega6Q5HC32.ok1238

def hc1240 : HCert := HCert.base LibAOmega6Q5HC33.c1240
theorem hok1240 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨198, (some 198), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc1240 = true := base_okH LibAOmega6Q5HC33.ok1240

def hc1242 : HCert := HCert.base LibAOmega6Q5HC33.c1242
theorem hok1242 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨199, (some 199), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc1242 = true := base_okH LibAOmega6Q5HC33.ok1242

def hc1246 : HCert := HCert.base LibAOmega6Q5HC33.c1246
theorem hok1246 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨200, (some 209), 1, none⟩, ⟨201, none, 1, none⟩, ⟨202, none, 1, none⟩] hc1246 = true := base_okH LibAOmega6Q5HC33.ok1246

def hc1250 : HCert := HCert.base LibAOmega6Q5HC33.c1250
theorem hok1250 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨210, none, 1, none⟩, ⟨211, (some 221), 1, none⟩, ⟨212, none, 1, none⟩] hc1250 = true := base_okH LibAOmega6Q5HC33.ok1250

def hc1253 : HCert := HCert.base LibAOmega6Q5HC33.c1253
theorem hok1253 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨223, (some 225), 1, none⟩] hc1253 = true := base_okH LibAOmega6Q5HC33.ok1253

def hc1255 : HCert := HCert.base LibAOmega6Q5HC33.c1255
theorem hok1255 : checkH holes [⟨2, (some 2), 1, (some 1)⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc1255 = true := base_okH LibAOmega6Q5HC33.ok1255

def hc1257 : HCert := HCert.base LibAOmega6Q5HC33.c1257
theorem hok1257 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, (some 1)⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc1257 = true := base_okH LibAOmega6Q5HC33.ok1257

def hc1259 : HCert := HCert.base LibAOmega6Q5HC33.c1259
theorem hok1259 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 2, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc1259 = true := base_okH LibAOmega6Q5HC33.ok1259

def hc1261 : HCert := HCert.base LibAOmega6Q5HC33.c1261
theorem hok1261 : checkH holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc1261 = true := base_okH LibAOmega6Q5HC33.ok1261

def hc1263 : HCert := HCert.base LibAOmega6Q5HC33.c1263
theorem hok1263 : checkH holes [⟨2, (some 2), 3, (some 3)⟩, ⟨4, (some 4), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc1263 = true := base_okH LibAOmega6Q5HC33.ok1263

def hc1265 : HCert := HCert.base LibAOmega6Q5HC33.c1265
theorem hok1265 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨18, (some 18), 2, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc1265 = true := base_okH LibAOmega6Q5HC33.ok1265

def hc1267 : HCert := HCert.base LibAOmega6Q5HC33.c1267
theorem hok1267 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 3, (some 3)⟩, ⟨18, (some 18), 2, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc1267 = true := base_okH LibAOmega6Q5HC33.ok1267

def hc1269 : HCert := HCert.base LibAOmega6Q5HC33.c1269
theorem hok1269 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 2, (some 2)⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc1269 = true := base_okH LibAOmega6Q5HC33.ok1269

def hc1271 : HCert := HCert.base LibAOmega6Q5HC33.c1271
theorem hok1271 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 3, (some 3)⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc1271 = true := base_okH LibAOmega6Q5HC33.ok1271

def hc1273 : HCert := HCert.base LibAOmega6Q5HC33.c1273
theorem hok1273 : checkH holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc1273 = true := base_okH LibAOmega6Q5HC33.ok1273

def hc1275 : HCert := HCert.base LibAOmega6Q5HC33.c1275
theorem hok1275 : checkH holes [⟨2, (some 2), 5, (some 5)⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc1275 = true := base_okH LibAOmega6Q5HC33.ok1275

def hc1277 : HCert := HCert.base LibAOmega6Q5HC33.c1277
theorem hok1277 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 4, (some 4)⟩, ⟨18, (some 18), 4, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc1277 = true := base_okH LibAOmega6Q5HC33.ok1277

def hc1279 : HCert := HCert.base LibAOmega6Q5HC33.c1279
theorem hok1279 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 4, (some 4)⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc1279 = true := base_okH LibAOmega6Q5HC33.ok1279

def hc1281 : HCert := HCert.base LibAOmega6Q5HC33.c1281
theorem hok1281 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 5, (some 5)⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc1281 = true := base_okH LibAOmega6Q5HC33.ok1281

def hc1283 : HCert := HCert.base LibAOmega6Q5HC33.c1283
theorem hok1283 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, (some 5)⟩, ⟨18, (some 18), 6, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc1283 = true := base_okH LibAOmega6Q5HC33.ok1283

def hc1285 : HCert := HCert.base LibAOmega6Q5HC33.c1285
theorem hok1285 : checkH holes [⟨2, (some 2), 6, (some 6)⟩, ⟨4, (some 4), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc1285 = true := base_okH LibAOmega6Q5HC33.ok1285

def hc1287 : HCert := HCert.base LibAOmega6Q5HC33.c1287
theorem hok1287 : checkH holes [⟨2, (some 2), 7, (some 7)⟩, ⟨4, (some 4), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc1287 = true := base_okH LibAOmega6Q5HC33.ok1287

def hc1289 : HCert := HCert.base LibAOmega6Q5HC33.c1289
theorem hok1289 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 6, (some 6)⟩, ⟨18, (some 18), 6, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc1289 = true := base_okH LibAOmega6Q5HC33.ok1289

def hc1291 : HCert := HCert.base LibAOmega6Q5HC33.c1291
theorem hok1291 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 7, (some 7)⟩, ⟨18, (some 18), 6, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc1291 = true := base_okH LibAOmega6Q5HC33.ok1291

def hc1293 : HCert := HCert.base LibAOmega6Q5HC33.c1293
theorem hok1293 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 6, (some 6)⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc1293 = true := base_okH LibAOmega6Q5HC33.ok1293

def hc1295 : HCert := HCert.base LibAOmega6Q5HC33.c1295
theorem hok1295 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 7, (some 7)⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc1295 = true := base_okH LibAOmega6Q5HC33.ok1295

def hc1301 : HCert := HCert.base LibAOmega6Q5HC34.c1301
theorem hok1301 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨210, (some 261), 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc1301 = true := base_okH LibAOmega6Q5HC34.ok1301

def hc1302 : HCert := HCert.base LibAOmega6Q5HC35.c1302
theorem hok1302 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨262, (some 312), 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc1302 = true := base_okH LibAOmega6Q5HC35.ok1302

def hc1303 : HCert := HCert.base LibAOmega6Q5HC35.c1303
theorem hok1303 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨313, (some 315), 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc1303 = true := base_okH LibAOmega6Q5HC35.ok1303

def hc1304 : HCert := HCert.base LibAOmega6Q5HC35.c1304
theorem hok1304 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨316, (some 420), 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc1304 = true := base_okH LibAOmega6Q5HC35.ok1304

def hc1305 : HCert := HCert.base LibAOmega6Q5HC35.c1305
theorem hok1305 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨421, (some 421), 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc1305 = true := base_okH LibAOmega6Q5HC35.ok1305

def hc1306 : HCert := HCert.base LibAOmega6Q5HC35.c1306
theorem hok1306 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨422, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc1306 = true := base_okH LibAOmega6Q5HC35.ok1306

def hc1308 : HCert := HCert.base LibAOmega6Q5HC35.c1308
theorem hok1308 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨19, (some 21), 1, none⟩, ⟨6, none, 1, none⟩, ⟨7, none, 1, none⟩, ⟨8, none, 1, none⟩] hc1308 = true := base_okH LibAOmega6Q5HC35.ok1308

def hc1314 : HCert := HCert.base LibAOmega6Q5HC35.c1314
theorem hok1314 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨23, (some 27), 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] hc1314 = true := base_okH LibAOmega6Q5HC35.ok1314

def hc1316 : HCert := HCert.base LibAOmega6Q5HC35.c1316
theorem hok1316 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] hc1316 = true := base_okH LibAOmega6Q5HC35.ok1316

def hc1318 : HCert := HCert.base LibAOmega6Q5HC35.c1318
theorem hok1318 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨29, (some 29), 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] hc1318 = true := base_okH LibAOmega6Q5HC35.ok1318

def hc1320 : HCert := HCert.base LibAOmega6Q5HC35.c1320
theorem hok1320 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] hc1320 = true := base_okH LibAOmega6Q5HC35.ok1320

def hc1322 : HCert := HCert.base LibAOmega6Q5HC35.c1322
theorem hok1322 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨31, (some 35), 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] hc1322 = true := base_okH LibAOmega6Q5HC35.ok1322

def hc1324 : HCert := HCert.base LibAOmega6Q5HC35.c1324
theorem hok1324 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] hc1324 = true := base_okH LibAOmega6Q5HC35.ok1324

def hc1326 : HCert := HCert.base LibAOmega6Q5HC35.c1326
theorem hok1326 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨37, (some 39), 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] hc1326 = true := base_okH LibAOmega6Q5HC35.ok1326

def hc1328 : HCert := HCert.base LibAOmega6Q5HC35.c1328
theorem hok1328 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨40, (some 40), 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] hc1328 = true := base_okH LibAOmega6Q5HC35.ok1328

def hc1330 : HCert := HCert.base LibAOmega6Q5HC35.c1330
theorem hok1330 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨41, (some 41), 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] hc1330 = true := base_okH LibAOmega6Q5HC35.ok1330

def hc1332 : HCert := HCert.base LibAOmega6Q5HC35.c1332
theorem hok1332 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨42, (some 42), 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] hc1332 = true := base_okH LibAOmega6Q5HC35.ok1332

def hc1334 : HCert := HCert.base LibAOmega6Q5HC35.c1334
theorem hok1334 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨43, (some 45), 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] hc1334 = true := base_okH LibAOmega6Q5HC35.ok1334

def hc1336 : HCert := HCert.base LibAOmega6Q5HC35.c1336
theorem hok1336 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨46, (some 46), 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] hc1336 = true := base_okH LibAOmega6Q5HC35.ok1336

def hc1338 : HCert := HCert.base LibAOmega6Q5HC35.c1338
theorem hok1338 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨47, (some 51), 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] hc1338 = true := base_okH LibAOmega6Q5HC35.ok1338

def hc1344 : HCert := HCert.base LibAOmega6Q5HC35.c1344
theorem hok1344 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨53, (some 57), 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] hc1344 = true := base_okH LibAOmega6Q5HC35.ok1344

def hc1350 : HCert := HCert.base LibAOmega6Q5HC35.c1350
theorem hok1350 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨59, (some 59), 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] hc1350 = true := base_okH LibAOmega6Q5HC35.ok1350

def hc1356 : HCert := HCert.base LibAOmega6Q5HC35.c1356
theorem hok1356 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨61, (some 65), 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] hc1356 = true := base_okH LibAOmega6Q5HC35.ok1356

def hc1362 : HCert := HCert.base LibAOmega6Q5HC35.c1362
theorem hok1362 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨67, (some 69), 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] hc1362 = true := base_okH LibAOmega6Q5HC35.ok1362

def hc1367 : HCert := HCert.base LibAOmega6Q5HC35.c1367
theorem hok1367 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨70, (some 70), 1, none⟩, ⟨71, (some 71), 1, none⟩, ⟨72, none, 1, none⟩] hc1367 = true := base_okH LibAOmega6Q5HC35.ok1367

def hc1370 : HCert := HCert.base LibAOmega6Q5HC35.c1370
theorem hok1370 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨70, (some 70), 1, none⟩, ⟨72, none, 1, none⟩, ⟨73, (some 77), 1, none⟩] hc1370 = true := base_okH LibAOmega6Q5HC35.ok1370

def hc1372 : HCert := HCert.base LibAOmega6Q5HC35.c1372
theorem hok1372 : checkH holes [⟨2, (some 2), 1, (some 1)⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨70, (some 70), 1, none⟩, ⟨72, none, 1, none⟩, ⟨78, none, 1, none⟩] hc1372 = true := base_okH LibAOmega6Q5HC35.ok1372

def hc1374 : HCert := HCert.base LibAOmega6Q5HC35.c1374
theorem hok1374 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, (some 1)⟩, ⟨70, (some 70), 1, none⟩, ⟨72, none, 1, none⟩, ⟨78, none, 1, none⟩] hc1374 = true := base_okH LibAOmega6Q5HC35.ok1374

def hc1376 : HCert := HCert.base LibAOmega6Q5HC35.c1376
theorem hok1376 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 2, none⟩, ⟨70, (some 70), 1, (some 1)⟩, ⟨72, none, 1, none⟩, ⟨78, none, 1, none⟩] hc1376 = true := base_okH LibAOmega6Q5HC35.ok1376

def hc1378 : HCert := HCert.base LibAOmega6Q5HC35.c1378
theorem hok1378 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨22, (some 22), 2, none⟩, ⟨70, (some 70), 2, none⟩, ⟨72, none, 1, none⟩, ⟨78, none, 1, none⟩] hc1378 = true := base_okH LibAOmega6Q5HC35.ok1378

def hc1380 : HCert := HCert.base LibAOmega6Q5HC35.c1380
theorem hok1380 : checkH holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 2, none⟩, ⟨22, (some 22), 2, none⟩, ⟨70, (some 70), 2, none⟩, ⟨72, none, 1, none⟩, ⟨78, none, 1, none⟩] hc1380 = true := base_okH LibAOmega6Q5HC35.ok1380

def hc1382 : HCert := HCert.base LibAOmega6Q5HC35.c1382
theorem hok1382 : checkH holes [⟨2, (some 2), 3, (some 3)⟩, ⟨4, (some 4), 2, none⟩, ⟨22, (some 22), 2, none⟩, ⟨70, (some 70), 2, none⟩, ⟨72, none, 1, none⟩, ⟨78, none, 1, none⟩] hc1382 = true := base_okH LibAOmega6Q5HC35.ok1382

def hc1384 : HCert := HCert.base LibAOmega6Q5HC35.c1384
theorem hok1384 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨22, (some 22), 2, none⟩, ⟨70, (some 70), 2, none⟩, ⟨72, none, 1, none⟩, ⟨78, none, 1, none⟩] hc1384 = true := base_okH LibAOmega6Q5HC35.ok1384

def hc1386 : HCert := HCert.base LibAOmega6Q5HC35.c1386
theorem hok1386 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 3, (some 3)⟩, ⟨22, (some 22), 2, none⟩, ⟨70, (some 70), 2, none⟩, ⟨72, none, 1, none⟩, ⟨78, none, 1, none⟩] hc1386 = true := base_okH LibAOmega6Q5HC35.ok1386

def hc1388 : HCert := HCert.base LibAOmega6Q5HC35.c1388
theorem hok1388 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨22, (some 22), 2, (some 2)⟩, ⟨70, (some 70), 2, none⟩, ⟨72, none, 1, none⟩, ⟨78, none, 1, none⟩] hc1388 = true := base_okH LibAOmega6Q5HC35.ok1388

def hc1390 : HCert := HCert.base LibAOmega6Q5HC35.c1390
theorem hok1390 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨22, (some 22), 3, (some 3)⟩, ⟨70, (some 70), 2, none⟩, ⟨72, none, 1, none⟩, ⟨78, none, 1, none⟩] hc1390 = true := base_okH LibAOmega6Q5HC35.ok1390

def hc1392 : HCert := HCert.base LibAOmega6Q5HC35.c1392
theorem hok1392 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨22, (some 22), 4, none⟩, ⟨70, (some 70), 2, (some 2)⟩, ⟨72, none, 1, none⟩, ⟨78, none, 1, none⟩] hc1392 = true := base_okH LibAOmega6Q5HC35.ok1392

def hc1394 : HCert := HCert.base LibAOmega6Q5HC35.c1394
theorem hok1394 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨22, (some 22), 4, none⟩, ⟨70, (some 70), 3, (some 3)⟩, ⟨72, none, 1, none⟩, ⟨78, none, 1, none⟩] hc1394 = true := base_okH LibAOmega6Q5HC35.ok1394

def hc1396 : HCert := HCert.base LibAOmega6Q5HC35.c1396
theorem hok1396 : checkH holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 4, none⟩, ⟨22, (some 22), 4, none⟩, ⟨70, (some 70), 4, none⟩, ⟨72, none, 1, none⟩, ⟨78, none, 1, none⟩] hc1396 = true := base_okH LibAOmega6Q5HC35.ok1396

def hc1398 : HCert := HCert.base LibAOmega6Q5HC35.c1398
theorem hok1398 : checkH holes [⟨2, (some 2), 5, (some 5)⟩, ⟨4, (some 4), 4, none⟩, ⟨22, (some 22), 4, none⟩, ⟨70, (some 70), 4, none⟩, ⟨72, none, 1, none⟩, ⟨78, none, 1, none⟩] hc1398 = true := base_okH LibAOmega6Q5HC35.ok1398

def hc1400 : HCert := HCert.base LibAOmega6Q5HC35.c1400
theorem hok1400 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 4, (some 4)⟩, ⟨22, (some 22), 4, none⟩, ⟨70, (some 70), 4, none⟩, ⟨72, none, 1, none⟩, ⟨78, none, 1, none⟩] hc1400 = true := base_okH LibAOmega6Q5HC35.ok1400

def hc1402 : HCert := HCert.base LibAOmega6Q5HC35.c1402
theorem hok1402 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨22, (some 22), 4, (some 4)⟩, ⟨70, (some 70), 4, none⟩, ⟨72, none, 1, none⟩, ⟨78, none, 1, none⟩] hc1402 = true := base_okH LibAOmega6Q5HC35.ok1402

def hc1404 : HCert := HCert.base LibAOmega6Q5HC35.c1404
theorem hok1404 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨22, (some 22), 5, (some 5)⟩, ⟨70, (some 70), 4, none⟩, ⟨72, none, 1, none⟩, ⟨78, none, 1, none⟩] hc1404 = true := base_okH LibAOmega6Q5HC35.ok1404

def hc1406 : HCert := HCert.base LibAOmega6Q5HC35.c1406
theorem hok1406 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨22, (some 22), 6, none⟩, ⟨70, (some 70), 4, (some 4)⟩, ⟨72, none, 1, none⟩, ⟨78, none, 1, none⟩] hc1406 = true := base_okH LibAOmega6Q5HC35.ok1406

def hc1408 : HCert := HCert.base LibAOmega6Q5HC35.c1408
theorem hok1408 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨22, (some 22), 6, none⟩, ⟨70, (some 70), 5, (some 5)⟩, ⟨72, none, 1, none⟩, ⟨78, none, 1, none⟩] hc1408 = true := base_okH LibAOmega6Q5HC35.ok1408

def hc1410 : HCert := HCert.base LibAOmega6Q5HC35.c1410
theorem hok1410 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, (some 5)⟩, ⟨22, (some 22), 6, none⟩, ⟨70, (some 70), 6, none⟩, ⟨72, none, 1, none⟩, ⟨78, none, 1, none⟩] hc1410 = true := base_okH LibAOmega6Q5HC35.ok1410

def hc1412 : HCert := HCert.base LibAOmega6Q5HC35.c1412
theorem hok1412 : checkH holes [⟨2, (some 2), 6, (some 6)⟩, ⟨4, (some 4), 6, none⟩, ⟨22, (some 22), 6, none⟩, ⟨70, (some 70), 6, none⟩, ⟨72, none, 1, none⟩, ⟨78, none, 1, none⟩] hc1412 = true := base_okH LibAOmega6Q5HC35.ok1412

def hc1414 : HCert := HCert.base LibAOmega6Q5HC35.c1414
theorem hok1414 : checkH holes [⟨2, (some 2), 7, (some 7)⟩, ⟨4, (some 4), 6, none⟩, ⟨22, (some 22), 6, none⟩, ⟨70, (some 70), 6, none⟩, ⟨72, none, 1, none⟩, ⟨78, none, 1, none⟩] hc1414 = true := base_okH LibAOmega6Q5HC35.ok1414

def hc1416 : HCert := HCert.base LibAOmega6Q5HC35.c1416
theorem hok1416 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 6, (some 6)⟩, ⟨22, (some 22), 6, none⟩, ⟨70, (some 70), 6, none⟩, ⟨72, none, 1, none⟩, ⟨78, none, 1, none⟩] hc1416 = true := base_okH LibAOmega6Q5HC35.ok1416

def hc1418 : HCert := HCert.base LibAOmega6Q5HC35.c1418
theorem hok1418 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 7, (some 7)⟩, ⟨22, (some 22), 6, none⟩, ⟨70, (some 70), 6, none⟩, ⟨72, none, 1, none⟩, ⟨78, none, 1, none⟩] hc1418 = true := base_okH LibAOmega6Q5HC35.ok1418

def hc1420 : HCert := HCert.base LibAOmega6Q5HC35.c1420
theorem hok1420 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 6, (some 6)⟩, ⟨70, (some 70), 6, none⟩, ⟨72, none, 1, none⟩, ⟨78, none, 1, none⟩] hc1420 = true := base_okH LibAOmega6Q5HC35.ok1420

def hc1422 : HCert := HCert.base LibAOmega6Q5HC35.c1422
theorem hok1422 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 7, (some 7)⟩, ⟨70, (some 70), 6, none⟩, ⟨72, none, 1, none⟩, ⟨78, none, 1, none⟩] hc1422 = true := base_okH LibAOmega6Q5HC35.ok1422

def hc1424 : HCert := HCert.base LibAOmega6Q5HC35.c1424
theorem hok1424 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨70, (some 70), 6, (some 6)⟩, ⟨72, none, 1, none⟩, ⟨78, none, 1, none⟩] hc1424 = true := base_okH LibAOmega6Q5HC35.ok1424

def hc1426 : HCert := HCert.base LibAOmega6Q5HC35.c1426
theorem hok1426 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨70, (some 70), 7, (some 7)⟩, ⟨72, none, 1, none⟩, ⟨78, none, 1, none⟩] hc1426 = true := base_okH LibAOmega6Q5HC35.ok1426

def hc1428 : HCert := HCert.base LibAOmega6Q5HC35.c1428
theorem hok1428 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨70, (some 70), 8, none⟩, ⟨72, (some 145), 1, none⟩, ⟨78, none, 1, none⟩] hc1428 = true := base_okH LibAOmega6Q5HC35.ok1428

def hc1431 : HCert := HCert.base LibAOmega6Q5HC35.c1431
theorem hok1431 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨70, (some 70), 8, none⟩, ⟨146, (some 147), 1, none⟩, ⟨147, none, 1, none⟩] hc1431 = true := base_okH LibAOmega6Q5HC35.ok1431

def hc1434 : HCert := HCert.base LibAOmega6Q5HC35.c1434
theorem hok1434 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨70, (some 70), 8, none⟩, ⟨148, none, 1, none⟩, ⟨149, (some 149), 1, none⟩] hc1434 = true := base_okH LibAOmega6Q5HC35.ok1434

def hc1442 : HCert := HCert.base LibAOmega6Q5HC35.c1442
theorem hok1442 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨70, (some 70), 8, none⟩, ⟨148, (some 163), 1, none⟩, ⟨150, none, 1, none⟩] hc1442 = true := base_okH LibAOmega6Q5HC35.ok1442

def hc1445 : HCert := HCert.base LibAOmega6Q5HC35.c1445
theorem hok1445 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨70, (some 70), 8, none⟩, ⟨164, (some 165), 1, none⟩, ⟨165, none, 1, none⟩] hc1445 = true := base_okH LibAOmega6Q5HC35.ok1445

def hc1448 : HCert := HCert.base LibAOmega6Q5HC35.c1448
theorem hok1448 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨70, (some 70), 8, none⟩, ⟨166, (some 178), 1, none⟩, ⟨167, (some 171), 1, none⟩] hc1448 = true := base_okH LibAOmega6Q5HC35.ok1448

def hc1451 : HCert := HCert.base LibAOmega6Q5HC35.c1451
theorem hok1451 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨70, (some 70), 8, none⟩, ⟨166, (some 169), 1, none⟩, ⟨172, none, 1, none⟩] hc1451 = true := base_okH LibAOmega6Q5HC35.ok1451

def hc1453 : HCert := HCert.base LibAOmega6Q5HC35.c1453
theorem hok1453 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨70, (some 70), 8, none⟩, ⟨170, (some 171), 1, none⟩, ⟨172, none, 1, none⟩] hc1453 = true := base_okH LibAOmega6Q5HC35.ok1453

def hc1456 : HCert := HCert.base LibAOmega6Q5HC35.c1456
theorem hok1456 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨70, (some 70), 8, none⟩, ⟨172, (some 172), 1, none⟩, ⟨173, (some 177), 1, none⟩] hc1456 = true := base_okH LibAOmega6Q5HC35.ok1456

def hc1458 : HCert := HCert.base LibAOmega6Q5HC35.c1458
theorem hok1458 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨70, (some 70), 8, none⟩, ⟨172, (some 172), 1, (some 1)⟩, ⟨178, none, 1, none⟩] hc1458 = true := base_okH LibAOmega6Q5HC35.ok1458

def hc1460 : HCert := HCert.base LibAOmega6Q5HC35.c1460
theorem hok1460 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨70, (some 70), 8, none⟩, ⟨172, (some 172), 2, (some 2)⟩, ⟨178, none, 1, none⟩] hc1460 = true := base_okH LibAOmega6Q5HC35.ok1460

def hc1462 : HCert := HCert.base LibAOmega6Q5HC35.c1462
theorem hok1462 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨70, (some 70), 8, none⟩, ⟨172, (some 172), 3, (some 3)⟩, ⟨178, none, 1, none⟩] hc1462 = true := base_okH LibAOmega6Q5HC35.ok1462

def hc1464 : HCert := HCert.base LibAOmega6Q5HC35.c1464
theorem hok1464 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨70, (some 70), 8, none⟩, ⟨172, (some 172), 4, (some 4)⟩, ⟨178, none, 1, none⟩] hc1464 = true := base_okH LibAOmega6Q5HC35.ok1464

def hc1466 : HCert := HCert.base LibAOmega6Q5HC35.c1466
theorem hok1466 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨70, (some 70), 8, none⟩, ⟨172, (some 172), 5, (some 5)⟩, ⟨178, none, 1, none⟩] hc1466 = true := base_okH LibAOmega6Q5HC35.ok1466

def hc1468 : HCert := HCert.base LibAOmega6Q5HC35.c1468
theorem hok1468 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨70, (some 70), 8, none⟩, ⟨172, (some 172), 6, (some 6)⟩, ⟨178, none, 1, none⟩] hc1468 = true := base_okH LibAOmega6Q5HC35.ok1468

def hc1469 : HCert := HCert.base LibAOmega6Q5HC36.c1469
theorem hok1469 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨70, (some 70), 8, none⟩, ⟨172, (some 172), 7, none⟩, ⟨178, none, 1, none⟩] hc1469 = true := base_okH LibAOmega6Q5HC36.ok1469

def hc1470 : HCert := HCert.base LibAOmega6Q5HC36.c1470
theorem hok1470 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨70, (some 70), 8, none⟩, ⟨173, (some 178), 1, none⟩, ⟨172, none, 1, none⟩] hc1470 = true := base_okH LibAOmega6Q5HC36.ok1470

def hc1471 : HCert := HCert.base LibAOmega6Q5HC36.c1471
theorem hok1471 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨70, (some 70), 8, none⟩, ⟨179, (some 179), 1, none⟩, ⟨150, none, 1, none⟩] hc1471 = true := base_okH LibAOmega6Q5HC36.ok1471

def hc1472 : HCert := HCert.base LibAOmega6Q5HC36.c1472
theorem hok1472 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨70, (some 70), 8, none⟩, ⟨180, (some 210), 1, none⟩, ⟨150, none, 1, none⟩] hc1472 = true := base_okH LibAOmega6Q5HC36.ok1472

def hc1473 : HCert := HCert.base LibAOmega6Q5HC36.c1473
theorem hok1473 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨70, (some 70), 8, none⟩, ⟨211, (some 220), 1, none⟩, ⟨150, none, 1, none⟩] hc1473 = true := base_okH LibAOmega6Q5HC36.ok1473

def hc1474 : HCert := HCert.base LibAOmega6Q5HC36.c1474
theorem hok1474 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨70, (some 70), 8, none⟩, ⟨221, (some 292), 1, none⟩, ⟨150, none, 1, none⟩] hc1474 = true := base_okH LibAOmega6Q5HC36.ok1474

def hc1475 : HCert := HCert.base LibAOmega6Q5HC36.c1475
theorem hok1475 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨70, (some 70), 8, none⟩, ⟨293, (some 297), 1, none⟩, ⟨150, none, 1, none⟩] hc1475 = true := base_okH LibAOmega6Q5HC36.ok1475

def hc1476 : HCert := HCert.base LibAOmega6Q5HC36.c1476
theorem hok1476 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨70, (some 70), 8, none⟩, ⟨298, none, 1, none⟩, ⟨150, none, 1, none⟩] hc1476 = true := base_okH LibAOmega6Q5HC36.ok1476

def hc1478 : HCert := HCert.base LibAOmega6Q5HC36.c1478
theorem hok1478 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨71, (some 71), 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] hc1478 = true := base_okH LibAOmega6Q5HC36.ok1478

def hc1483 : HCert := HCert.base LibAOmega6Q5HC36.c1483
theorem hok1483 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨73, (some 77), 1, none⟩, ⟨74, none, 1, none⟩] hc1483 = true := base_okH LibAOmega6Q5HC36.ok1483

def hc1486 : HCert := HCert.base LibAOmega6Q5HC36.c1486
theorem hok1486 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨78, none, 1, none⟩, ⟨79, (some 81), 1, none⟩] hc1486 = true := base_okH LibAOmega6Q5HC36.ok1486

def hc1488 : HCert := HCert.base LibAOmega6Q5HC36.c1488
theorem hok1488 : checkH holes [⟨2, (some 2), 1, (some 1)⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] hc1488 = true := base_okH LibAOmega6Q5HC36.ok1488

def hc1490 : HCert := HCert.base LibAOmega6Q5HC36.c1490
theorem hok1490 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, (some 1)⟩, ⟨72, (some 72), 1, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] hc1490 = true := base_okH LibAOmega6Q5HC36.ok1490

def hc1492 : HCert := HCert.base LibAOmega6Q5HC36.c1492
theorem hok1492 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨22, (some 22), 2, none⟩, ⟨72, (some 72), 1, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] hc1492 = true := base_okH LibAOmega6Q5HC36.ok1492

def hc1494 : HCert := HCert.base LibAOmega6Q5HC36.c1494
theorem hok1494 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨22, (some 22), 2, none⟩, ⟨72, (some 72), 1, (some 1)⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] hc1494 = true := base_okH LibAOmega6Q5HC36.ok1494

def hc1496 : HCert := HCert.base LibAOmega6Q5HC36.c1496
theorem hok1496 : checkH holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 2, none⟩, ⟨22, (some 22), 2, none⟩, ⟨72, (some 72), 2, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] hc1496 = true := base_okH LibAOmega6Q5HC36.ok1496

def hc1498 : HCert := HCert.base LibAOmega6Q5HC36.c1498
theorem hok1498 : checkH holes [⟨2, (some 2), 3, (some 3)⟩, ⟨4, (some 4), 2, none⟩, ⟨22, (some 22), 2, none⟩, ⟨72, (some 72), 2, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] hc1498 = true := base_okH LibAOmega6Q5HC36.ok1498

def hc1500 : HCert := HCert.base LibAOmega6Q5HC36.c1500
theorem hok1500 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨22, (some 22), 2, none⟩, ⟨72, (some 72), 2, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] hc1500 = true := base_okH LibAOmega6Q5HC36.ok1500

def hc1502 : HCert := HCert.base LibAOmega6Q5HC36.c1502
theorem hok1502 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 3, (some 3)⟩, ⟨22, (some 22), 2, none⟩, ⟨72, (some 72), 2, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] hc1502 = true := base_okH LibAOmega6Q5HC36.ok1502

def hc1504 : HCert := HCert.base LibAOmega6Q5HC36.c1504
theorem hok1504 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨22, (some 22), 2, (some 2)⟩, ⟨72, (some 72), 2, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] hc1504 = true := base_okH LibAOmega6Q5HC36.ok1504

def hc1506 : HCert := HCert.base LibAOmega6Q5HC36.c1506
theorem hok1506 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨22, (some 22), 3, (some 3)⟩, ⟨72, (some 72), 2, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] hc1506 = true := base_okH LibAOmega6Q5HC36.ok1506

def hc1508 : HCert := HCert.base LibAOmega6Q5HC36.c1508
theorem hok1508 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨22, (some 22), 4, none⟩, ⟨72, (some 72), 2, (some 2)⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] hc1508 = true := base_okH LibAOmega6Q5HC36.ok1508

def hc1510 : HCert := HCert.base LibAOmega6Q5HC36.c1510
theorem hok1510 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨22, (some 22), 4, none⟩, ⟨72, (some 72), 3, (some 3)⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] hc1510 = true := base_okH LibAOmega6Q5HC36.ok1510

def hc1512 : HCert := HCert.base LibAOmega6Q5HC36.c1512
theorem hok1512 : checkH holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 4, none⟩, ⟨22, (some 22), 4, none⟩, ⟨72, (some 72), 4, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] hc1512 = true := base_okH LibAOmega6Q5HC36.ok1512

def hc1514 : HCert := HCert.base LibAOmega6Q5HC36.c1514
theorem hok1514 : checkH holes [⟨2, (some 2), 5, (some 5)⟩, ⟨4, (some 4), 4, none⟩, ⟨22, (some 22), 4, none⟩, ⟨72, (some 72), 4, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] hc1514 = true := base_okH LibAOmega6Q5HC36.ok1514

def hc1516 : HCert := HCert.base LibAOmega6Q5HC36.c1516
theorem hok1516 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 4, (some 4)⟩, ⟨22, (some 22), 4, none⟩, ⟨72, (some 72), 4, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] hc1516 = true := base_okH LibAOmega6Q5HC36.ok1516

def hc1518 : HCert := HCert.base LibAOmega6Q5HC36.c1518
theorem hok1518 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨22, (some 22), 4, (some 4)⟩, ⟨72, (some 72), 4, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] hc1518 = true := base_okH LibAOmega6Q5HC36.ok1518

def hc1520 : HCert := HCert.base LibAOmega6Q5HC36.c1520
theorem hok1520 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨22, (some 22), 5, (some 5)⟩, ⟨72, (some 72), 4, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] hc1520 = true := base_okH LibAOmega6Q5HC36.ok1520

def hc1522 : HCert := HCert.base LibAOmega6Q5HC37.c1522
theorem hok1522 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨22, (some 22), 6, none⟩, ⟨72, (some 72), 4, (some 4)⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] hc1522 = true := base_okH LibAOmega6Q5HC37.ok1522

def hc1524 : HCert := HCert.base LibAOmega6Q5HC37.c1524
theorem hok1524 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, (some 5)⟩, ⟨22, (some 22), 6, none⟩, ⟨72, (some 72), 5, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] hc1524 = true := base_okH LibAOmega6Q5HC37.ok1524

def hc1526 : HCert := HCert.base LibAOmega6Q5HC37.c1526
theorem hok1526 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 6, none⟩, ⟨22, (some 22), 6, none⟩, ⟨72, (some 72), 5, (some 5)⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] hc1526 = true := base_okH LibAOmega6Q5HC37.ok1526

def hc1528 : HCert := HCert.base LibAOmega6Q5HC37.c1528
theorem hok1528 : checkH holes [⟨2, (some 2), 6, (some 6)⟩, ⟨4, (some 4), 6, none⟩, ⟨22, (some 22), 6, none⟩, ⟨72, (some 72), 6, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] hc1528 = true := base_okH LibAOmega6Q5HC37.ok1528

def hc1530 : HCert := HCert.base LibAOmega6Q5HC37.c1530
theorem hok1530 : checkH holes [⟨2, (some 2), 7, (some 7)⟩, ⟨4, (some 4), 6, none⟩, ⟨22, (some 22), 6, none⟩, ⟨72, (some 72), 6, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] hc1530 = true := base_okH LibAOmega6Q5HC37.ok1530

def hc1532 : HCert := HCert.base LibAOmega6Q5HC37.c1532
theorem hok1532 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 6, (some 6)⟩, ⟨22, (some 22), 6, none⟩, ⟨72, (some 72), 6, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] hc1532 = true := base_okH LibAOmega6Q5HC37.ok1532

def hc1534 : HCert := HCert.base LibAOmega6Q5HC37.c1534
theorem hok1534 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 7, (some 7)⟩, ⟨22, (some 22), 6, none⟩, ⟨72, (some 72), 6, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] hc1534 = true := base_okH LibAOmega6Q5HC37.ok1534

def hc1536 : HCert := HCert.base LibAOmega6Q5HC37.c1536
theorem hok1536 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 6, (some 6)⟩, ⟨72, (some 72), 6, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] hc1536 = true := base_okH LibAOmega6Q5HC37.ok1536

def hc1538 : HCert := HCert.base LibAOmega6Q5HC37.c1538
theorem hok1538 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 7, (some 7)⟩, ⟨72, (some 72), 6, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] hc1538 = true := base_okH LibAOmega6Q5HC37.ok1538

def hc1540 : HCert := HCert.base LibAOmega6Q5HC38.c1540
theorem hok1540 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨72, (some 72), 6, (some 6)⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] hc1540 = true := base_okH LibAOmega6Q5HC38.ok1540

def hc1541 : HCert := HCert.base LibAOmega6Q5HC39.c1541
theorem hok1541 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨72, (some 72), 7, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] hc1541 = true := base_okH LibAOmega6Q5HC39.ok1541

def hc1543 : HCert := HCert.base LibAOmega6Q5HC39.c1543
theorem hok1543 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨73, (some 77), 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] hc1543 = true := base_okH LibAOmega6Q5HC39.ok1543

def hc1549 : HCert := HCert.base LibAOmega6Q5HC39.c1549
theorem hok1549 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨79, (some 81), 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] hc1549 = true := base_okH LibAOmega6Q5HC39.ok1549

def hc1555 : HCert := HCert.base LibAOmega6Q5HC39.c1555
theorem hok1555 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨83, (some 87), 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] hc1555 = true := base_okH LibAOmega6Q5HC39.ok1555

def hc1561 : HCert := HCert.base LibAOmega6Q5HC39.c1561
theorem hok1561 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨89, (some 95), 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] hc1561 = true := base_okH LibAOmega6Q5HC39.ok1561

def hc1566 : HCert := HCert.base LibAOmega6Q5HC40.c1566
theorem hok1566 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨97, none, 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] hc1566 = true := base_okH LibAOmega6Q5HC40.ok1566

def hc1568 : HCert := HCert.base LibAOmega6Q5HC40.c1568
theorem hok1568 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨23, (some 27), 1, none⟩, ⟨6, none, 1, none⟩, ⟨7, none, 1, none⟩, ⟨8, none, 1, none⟩] hc1568 = true := base_okH LibAOmega6Q5HC40.ok1568

def hc1574 : HCert := HCert.base LibAOmega6Q5HC40.c1574
theorem hok1574 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨29, (some 29), 1, none⟩, ⟨30, none, 1, none⟩, ⟨31, none, 1, none⟩] hc1574 = true := base_okH LibAOmega6Q5HC40.ok1574

def hc1580 : HCert := HCert.base LibAOmega6Q5HC40.c1580
theorem hok1580 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨31, (some 35), 1, none⟩, ⟨30, none, 1, none⟩, ⟨31, none, 1, none⟩] hc1580 = true := base_okH LibAOmega6Q5HC40.ok1580

def hc1586 : HCert := HCert.base LibAOmega6Q5HC40.c1586
theorem hok1586 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨37, (some 39), 1, none⟩, ⟨30, none, 1, none⟩, ⟨31, none, 1, none⟩] hc1586 = true := base_okH LibAOmega6Q5HC40.ok1586

def hc1592 : HCert := HCert.base LibAOmega6Q5HC40.c1592
theorem hok1592 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨41, (some 41), 1, none⟩, ⟨30, none, 1, none⟩, ⟨31, none, 1, none⟩] hc1592 = true := base_okH LibAOmega6Q5HC40.ok1592

def hc1597 : HCert := HCert.base LibAOmega6Q5HC40.c1597
theorem hok1597 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨42, (some 42), 1, none⟩, ⟨43, (some 45), 1, none⟩, ⟨44, none, 1, none⟩] hc1597 = true := base_okH LibAOmega6Q5HC40.ok1597

def hc1600 : HCert := HCert.base LibAOmega6Q5HC40.c1600
theorem hok1600 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨42, (some 42), 1, none⟩, ⟨46, none, 1, none⟩, ⟨47, (some 51), 1, none⟩] hc1600 = true := base_okH LibAOmega6Q5HC40.ok1600

def hc1602 : HCert := HCert.base LibAOmega6Q5HC40.c1602
theorem hok1602 : checkH holes [⟨2, (some 2), 1, (some 1)⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨42, (some 42), 1, none⟩, ⟨46, none, 1, none⟩, ⟨52, none, 1, none⟩] hc1602 = true := base_okH LibAOmega6Q5HC40.ok1602

def hc1604 : HCert := HCert.base LibAOmega6Q5HC40.c1604
theorem hok1604 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨42, (some 42), 1, (some 1)⟩, ⟨46, none, 1, none⟩, ⟨52, none, 1, none⟩] hc1604 = true := base_okH LibAOmega6Q5HC40.ok1604

def hc1606 : HCert := HCert.base LibAOmega6Q5HC40.c1606
theorem hok1606 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨28, (some 28), 1, none⟩, ⟨42, (some 42), 2, none⟩, ⟨46, none, 1, none⟩, ⟨52, none, 1, none⟩] hc1606 = true := base_okH LibAOmega6Q5HC40.ok1606

def hc1608 : HCert := HCert.base LibAOmega6Q5HC41.c1608
theorem hok1608 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨28, (some 28), 1, (some 1)⟩, ⟨42, (some 42), 2, none⟩, ⟨46, none, 1, none⟩, ⟨52, none, 1, none⟩] hc1608 = true := base_okH LibAOmega6Q5HC41.ok1608

def hc1610 : HCert := HCert.base LibAOmega6Q5HC41.c1610
theorem hok1610 : checkH holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 2, none⟩, ⟨28, (some 28), 2, none⟩, ⟨42, (some 42), 2, none⟩, ⟨46, none, 1, none⟩, ⟨52, none, 1, none⟩] hc1610 = true := base_okH LibAOmega6Q5HC41.ok1610

def hc1612 : HCert := HCert.base LibAOmega6Q5HC41.c1612
theorem hok1612 : checkH holes [⟨2, (some 2), 3, (some 3)⟩, ⟨4, (some 4), 2, none⟩, ⟨28, (some 28), 2, none⟩, ⟨42, (some 42), 2, none⟩, ⟨46, none, 1, none⟩, ⟨52, none, 1, none⟩] hc1612 = true := base_okH LibAOmega6Q5HC41.ok1612

def hc1614 : HCert := HCert.base LibAOmega6Q5HC41.c1614
theorem hok1614 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨28, (some 28), 2, none⟩, ⟨42, (some 42), 2, none⟩, ⟨46, none, 1, none⟩, ⟨52, none, 1, none⟩] hc1614 = true := base_okH LibAOmega6Q5HC41.ok1614

def hc1616 : HCert := HCert.base LibAOmega6Q5HC41.c1616
theorem hok1616 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 3, (some 3)⟩, ⟨28, (some 28), 2, none⟩, ⟨42, (some 42), 2, none⟩, ⟨46, none, 1, none⟩, ⟨52, none, 1, none⟩] hc1616 = true := base_okH LibAOmega6Q5HC41.ok1616

def hc1618 : HCert := HCert.base LibAOmega6Q5HC41.c1618
theorem hok1618 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨28, (some 28), 2, (some 2)⟩, ⟨42, (some 42), 2, none⟩, ⟨46, none, 1, none⟩, ⟨52, none, 1, none⟩] hc1618 = true := base_okH LibAOmega6Q5HC41.ok1618

def hc1620 : HCert := HCert.base LibAOmega6Q5HC41.c1620
theorem hok1620 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨28, (some 28), 3, (some 3)⟩, ⟨42, (some 42), 2, none⟩, ⟨46, none, 1, none⟩, ⟨52, none, 1, none⟩] hc1620 = true := base_okH LibAOmega6Q5HC41.ok1620

def hc1622 : HCert := HCert.base LibAOmega6Q5HC41.c1622
theorem hok1622 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨28, (some 28), 4, none⟩, ⟨42, (some 42), 2, (some 2)⟩, ⟨46, none, 1, none⟩, ⟨52, none, 1, none⟩] hc1622 = true := base_okH LibAOmega6Q5HC41.ok1622

def hc1624 : HCert := HCert.base LibAOmega6Q5HC41.c1624
theorem hok1624 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨28, (some 28), 4, none⟩, ⟨42, (some 42), 3, (some 3)⟩, ⟨46, none, 1, none⟩, ⟨52, none, 1, none⟩] hc1624 = true := base_okH LibAOmega6Q5HC41.ok1624

def hc1626 : HCert := HCert.base LibAOmega6Q5HC41.c1626
theorem hok1626 : checkH holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 4, none⟩, ⟨28, (some 28), 4, none⟩, ⟨42, (some 42), 4, none⟩, ⟨46, none, 1, none⟩, ⟨52, none, 1, none⟩] hc1626 = true := base_okH LibAOmega6Q5HC41.ok1626

def hc1628 : HCert := HCert.base LibAOmega6Q5HC41.c1628
theorem hok1628 : checkH holes [⟨2, (some 2), 5, (some 5)⟩, ⟨4, (some 4), 4, none⟩, ⟨28, (some 28), 4, none⟩, ⟨42, (some 42), 4, none⟩, ⟨46, none, 1, none⟩, ⟨52, none, 1, none⟩] hc1628 = true := base_okH LibAOmega6Q5HC41.ok1628

def hc1630 : HCert := HCert.base LibAOmega6Q5HC41.c1630
theorem hok1630 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 4, (some 4)⟩, ⟨28, (some 28), 4, none⟩, ⟨42, (some 42), 4, none⟩, ⟨46, none, 1, none⟩, ⟨52, none, 1, none⟩] hc1630 = true := base_okH LibAOmega6Q5HC41.ok1630

def hc1632 : HCert := HCert.base LibAOmega6Q5HC41.c1632
theorem hok1632 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨28, (some 28), 4, (some 4)⟩, ⟨42, (some 42), 4, none⟩, ⟨46, none, 1, none⟩, ⟨52, none, 1, none⟩] hc1632 = true := base_okH LibAOmega6Q5HC41.ok1632

def hc1634 : HCert := HCert.base LibAOmega6Q5HC41.c1634
theorem hok1634 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨28, (some 28), 5, none⟩, ⟨42, (some 42), 4, (some 4)⟩, ⟨46, none, 1, none⟩, ⟨52, none, 1, none⟩] hc1634 = true := base_okH LibAOmega6Q5HC41.ok1634

def hc1636 : HCert := HCert.base LibAOmega6Q5HC41.c1636
theorem hok1636 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨28, (some 28), 5, none⟩, ⟨42, (some 42), 5, (some 5)⟩, ⟨46, none, 1, none⟩, ⟨52, none, 1, none⟩] hc1636 = true := base_okH LibAOmega6Q5HC41.ok1636

def hc1638 : HCert := HCert.base LibAOmega6Q5HC41.c1638
theorem hok1638 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, (some 5)⟩, ⟨28, (some 28), 5, none⟩, ⟨42, (some 42), 6, none⟩, ⟨46, none, 1, none⟩, ⟨52, none, 1, none⟩] hc1638 = true := base_okH LibAOmega6Q5HC41.ok1638

def hc1640 : HCert := HCert.base LibAOmega6Q5HC41.c1640
theorem hok1640 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 6, none⟩, ⟨28, (some 28), 5, (some 5)⟩, ⟨42, (some 42), 6, none⟩, ⟨46, none, 1, none⟩, ⟨52, none, 1, none⟩] hc1640 = true := base_okH LibAOmega6Q5HC41.ok1640

def hc1642 : HCert := HCert.base LibAOmega6Q5HC41.c1642
theorem hok1642 : checkH holes [⟨2, (some 2), 6, (some 6)⟩, ⟨4, (some 4), 6, none⟩, ⟨28, (some 28), 6, none⟩, ⟨42, (some 42), 6, none⟩, ⟨46, none, 1, none⟩, ⟨52, none, 1, none⟩] hc1642 = true := base_okH LibAOmega6Q5HC41.ok1642

def hc1644 : HCert := HCert.base LibAOmega6Q5HC41.c1644
theorem hok1644 : checkH holes [⟨2, (some 2), 7, (some 7)⟩, ⟨4, (some 4), 6, none⟩, ⟨28, (some 28), 6, none⟩, ⟨42, (some 42), 6, none⟩, ⟨46, none, 1, none⟩, ⟨52, none, 1, none⟩] hc1644 = true := base_okH LibAOmega6Q5HC41.ok1644

def hc1646 : HCert := HCert.base LibAOmega6Q5HC41.c1646
theorem hok1646 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 6, (some 6)⟩, ⟨28, (some 28), 6, none⟩, ⟨42, (some 42), 6, none⟩, ⟨46, none, 1, none⟩, ⟨52, none, 1, none⟩] hc1646 = true := base_okH LibAOmega6Q5HC41.ok1646

def hc1648 : HCert := HCert.base LibAOmega6Q5HC41.c1648
theorem hok1648 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 7, (some 7)⟩, ⟨28, (some 28), 6, none⟩, ⟨42, (some 42), 6, none⟩, ⟨46, none, 1, none⟩, ⟨52, none, 1, none⟩] hc1648 = true := base_okH LibAOmega6Q5HC41.ok1648

def hc1650 : HCert := HCert.base LibAOmega6Q5HC41.c1650
theorem hok1650 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 6, (some 6)⟩, ⟨42, (some 42), 6, none⟩, ⟨46, none, 1, none⟩, ⟨52, none, 1, none⟩] hc1650 = true := base_okH LibAOmega6Q5HC41.ok1650

def hc1652 : HCert := HCert.base LibAOmega6Q5HC41.c1652
theorem hok1652 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 7, (some 7)⟩, ⟨42, (some 42), 6, none⟩, ⟨46, none, 1, none⟩, ⟨52, none, 1, none⟩] hc1652 = true := base_okH LibAOmega6Q5HC41.ok1652

def hc1654 : HCert := HCert.base LibAOmega6Q5HC41.c1654
theorem hok1654 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨42, (some 42), 6, (some 6)⟩, ⟨46, none, 1, none⟩, ⟨52, none, 1, none⟩] hc1654 = true := base_okH LibAOmega6Q5HC41.ok1654

def hc1656 : HCert := HCert.base LibAOmega6Q5HC41.c1656
theorem hok1656 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨42, (some 42), 7, (some 7)⟩, ⟨46, none, 1, none⟩, ⟨52, none, 1, none⟩] hc1656 = true := base_okH LibAOmega6Q5HC41.ok1656

def hc1658 : HCert := HCert.base LibAOmega6Q5HC41.c1658
theorem hok1658 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨42, (some 42), 8, none⟩, ⟨46, (some 93), 1, none⟩, ⟨52, none, 1, none⟩] hc1658 = true := base_okH LibAOmega6Q5HC41.ok1658

def hc1661 : HCert := HCert.base LibAOmega6Q5HC41.c1661
theorem hok1661 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨42, (some 42), 8, none⟩, ⟨94, (some 95), 1, none⟩, ⟨95, none, 1, none⟩] hc1661 = true := base_okH LibAOmega6Q5HC41.ok1661

def hc1664 : HCert := HCert.base LibAOmega6Q5HC41.c1664
theorem hok1664 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨42, (some 42), 8, none⟩, ⟨96, none, 1, none⟩, ⟨97, (some 99), 1, none⟩] hc1664 = true := base_okH LibAOmega6Q5HC41.ok1664

def hc1668 : HCert := HCert.base LibAOmega6Q5HC41.c1668
theorem hok1668 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨42, (some 42), 8, none⟩, ⟨96, (some 144), 1, none⟩, ⟨100, none, 1, none⟩] hc1668 = true := base_okH LibAOmega6Q5HC41.ok1668

def hc1671 : HCert := HCert.base LibAOmega6Q5HC41.c1671
theorem hok1671 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨42, (some 42), 8, none⟩, ⟨145, (some 147), 1, none⟩, ⟨146, none, 1, none⟩] hc1671 = true := base_okH LibAOmega6Q5HC41.ok1671

def hc1674 : HCert := HCert.base LibAOmega6Q5HC41.c1674
theorem hok1674 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨42, (some 42), 8, none⟩, ⟨148, (some 192), 1, none⟩, ⟨149, (some 149), 1, none⟩] hc1674 = true := base_okH LibAOmega6Q5HC41.ok1674

def hc1676 : HCert := HCert.base LibAOmega6Q5HC41.c1676
theorem hok1676 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨42, (some 42), 8, none⟩, ⟨148, (some 170), 1, none⟩, ⟨150, none, 1, none⟩] hc1676 = true := base_okH LibAOmega6Q5HC41.ok1676

def hc1679 : HCert := HCert.base LibAOmega6Q5HC41.c1679
theorem hok1679 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨42, (some 42), 8, none⟩, ⟨171, (some 171), 1, none⟩, ⟨172, none, 1, none⟩] hc1679 = true := base_okH LibAOmega6Q5HC41.ok1679

def hc1682 : HCert := HCert.base LibAOmega6Q5HC41.c1682
theorem hok1682 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨42, (some 42), 8, none⟩, ⟨172, (some 192), 1, none⟩, ⟨173, (some 177), 1, none⟩] hc1682 = true := base_okH LibAOmega6Q5HC41.ok1682

def hc1686 : HCert := HCert.base LibAOmega6Q5HC42.c1686
theorem hok1686 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨42, (some 42), 8, none⟩, ⟨172, (some 176), 1, none⟩, ⟨178, none, 1, none⟩] hc1686 = true := base_okH LibAOmega6Q5HC42.ok1686

def hc1687 : HCert := HCert.base LibAOmega6Q5HC43.c1687
theorem hok1687 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨42, (some 42), 8, none⟩, ⟨177, (some 180), 1, none⟩, ⟨178, none, 1, none⟩] hc1687 = true := base_okH LibAOmega6Q5HC43.ok1687

def hc1688 : HCert := HCert.base LibAOmega6Q5HC43.c1688
theorem hok1688 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨42, (some 42), 8, none⟩, ⟨181, (some 182), 1, none⟩, ⟨178, none, 1, none⟩] hc1688 = true := base_okH LibAOmega6Q5HC43.ok1688

def hc1689 : HCert := HCert.base LibAOmega6Q5HC43.c1689
theorem hok1689 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨42, (some 42), 8, none⟩, ⟨183, (some 192), 1, none⟩, ⟨178, none, 1, none⟩] hc1689 = true := base_okH LibAOmega6Q5HC43.ok1689

def hc1690 : HCert := HCert.base LibAOmega6Q5HC43.c1690
theorem hok1690 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨42, (some 42), 8, none⟩, ⟨193, (some 193), 1, none⟩, ⟨100, none, 1, none⟩] hc1690 = true := base_okH LibAOmega6Q5HC43.ok1690

def hc1691 : HCert := HCert.base LibAOmega6Q5HC43.c1691
theorem hok1691 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨42, (some 42), 8, none⟩, ⟨194, none, 1, none⟩, ⟨100, none, 1, none⟩] hc1691 = true := base_okH LibAOmega6Q5HC43.ok1691

def hc1693 : HCert := HCert.base LibAOmega6Q5HC43.c1693
theorem hok1693 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨43, (some 45), 1, none⟩, ⟨30, none, 1, none⟩, ⟨31, none, 1, none⟩] hc1693 = true := base_okH LibAOmega6Q5HC43.ok1693

def hc1699 : HCert := HCert.base LibAOmega6Q5HC43.c1699
theorem hok1699 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨47, (some 51), 1, none⟩, ⟨30, none, 1, none⟩, ⟨31, none, 1, none⟩] hc1699 = true := base_okH LibAOmega6Q5HC43.ok1699

def hc1705 : HCert := HCert.base LibAOmega6Q5HC43.c1705
theorem hok1705 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨53, (some 57), 1, none⟩, ⟨30, none, 1, none⟩, ⟨31, none, 1, none⟩] hc1705 = true := base_okH LibAOmega6Q5HC43.ok1705

def hc1707 : HCert := HCert.base LibAOmega6Q5HC43.c1707
theorem hok1707 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨58, (some 58), 1, none⟩, ⟨30, none, 1, none⟩, ⟨31, none, 1, none⟩] hc1707 = true := base_okH LibAOmega6Q5HC43.ok1707

def hc1709 : HCert := HCert.base LibAOmega6Q5HC43.c1709
theorem hok1709 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨59, (some 59), 1, none⟩, ⟨30, none, 1, none⟩, ⟨31, none, 1, none⟩] hc1709 = true := base_okH LibAOmega6Q5HC43.ok1709

def hc1714 : HCert := HCert.base LibAOmega6Q5HC43.c1714
theorem hok1714 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨61, (some 65), 1, none⟩, ⟨62, none, 1, none⟩] hc1714 = true := base_okH LibAOmega6Q5HC43.ok1714

def hc1717 : HCert := HCert.base LibAOmega6Q5HC43.c1717
theorem hok1717 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨66, none, 1, none⟩, ⟨67, (some 69), 1, none⟩] hc1717 = true := base_okH LibAOmega6Q5HC43.ok1717

def hc1719 : HCert := HCert.base LibAOmega6Q5HC43.c1719
theorem hok1719 : checkH holes [⟨2, (some 2), 1, (some 1)⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] hc1719 = true := base_okH LibAOmega6Q5HC43.ok1719

def hc1721 : HCert := HCert.base LibAOmega6Q5HC43.c1721
theorem hok1721 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨28, (some 28), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] hc1721 = true := base_okH LibAOmega6Q5HC43.ok1721

def hc1723 : HCert := HCert.base LibAOmega6Q5HC44.c1723
theorem hok1723 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨28, (some 28), 1, (some 1)⟩, ⟨60, (some 60), 1, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] hc1723 = true := base_okH LibAOmega6Q5HC44.ok1723

def hc1725 : HCert := HCert.base LibAOmega6Q5HC44.c1725
theorem hok1725 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨28, (some 28), 2, none⟩, ⟨60, (some 60), 1, (some 1)⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] hc1725 = true := base_okH LibAOmega6Q5HC44.ok1725

def hc1727 : HCert := HCert.base LibAOmega6Q5HC44.c1727
theorem hok1727 : checkH holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 2, none⟩, ⟨28, (some 28), 2, none⟩, ⟨60, (some 60), 2, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] hc1727 = true := base_okH LibAOmega6Q5HC44.ok1727

def hc1729 : HCert := HCert.base LibAOmega6Q5HC44.c1729
theorem hok1729 : checkH holes [⟨2, (some 2), 3, (some 3)⟩, ⟨4, (some 4), 2, none⟩, ⟨28, (some 28), 2, none⟩, ⟨60, (some 60), 2, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] hc1729 = true := base_okH LibAOmega6Q5HC44.ok1729

def hc1731 : HCert := HCert.base LibAOmega6Q5HC44.c1731
theorem hok1731 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨28, (some 28), 2, none⟩, ⟨60, (some 60), 2, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] hc1731 = true := base_okH LibAOmega6Q5HC44.ok1731

def hc1733 : HCert := HCert.base LibAOmega6Q5HC44.c1733
theorem hok1733 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 3, (some 3)⟩, ⟨28, (some 28), 2, none⟩, ⟨60, (some 60), 2, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] hc1733 = true := base_okH LibAOmega6Q5HC44.ok1733

def hc1735 : HCert := HCert.base LibAOmega6Q5HC44.c1735
theorem hok1735 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨28, (some 28), 2, (some 2)⟩, ⟨60, (some 60), 2, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] hc1735 = true := base_okH LibAOmega6Q5HC44.ok1735

def hc1737 : HCert := HCert.base LibAOmega6Q5HC44.c1737
theorem hok1737 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨28, (some 28), 3, (some 3)⟩, ⟨60, (some 60), 2, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] hc1737 = true := base_okH LibAOmega6Q5HC44.ok1737

def hc1739 : HCert := HCert.base LibAOmega6Q5HC44.c1739
theorem hok1739 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨28, (some 28), 4, none⟩, ⟨60, (some 60), 2, (some 2)⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] hc1739 = true := base_okH LibAOmega6Q5HC44.ok1739

def hc1741 : HCert := HCert.base LibAOmega6Q5HC44.c1741
theorem hok1741 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨28, (some 28), 4, none⟩, ⟨60, (some 60), 3, (some 3)⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] hc1741 = true := base_okH LibAOmega6Q5HC44.ok1741

def hc1743 : HCert := HCert.base LibAOmega6Q5HC44.c1743
theorem hok1743 : checkH holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 4, none⟩, ⟨28, (some 28), 4, none⟩, ⟨60, (some 60), 4, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] hc1743 = true := base_okH LibAOmega6Q5HC44.ok1743

def hc1745 : HCert := HCert.base LibAOmega6Q5HC44.c1745
theorem hok1745 : checkH holes [⟨2, (some 2), 5, (some 5)⟩, ⟨4, (some 4), 4, none⟩, ⟨28, (some 28), 4, none⟩, ⟨60, (some 60), 4, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] hc1745 = true := base_okH LibAOmega6Q5HC44.ok1745

def hc1747 : HCert := HCert.base LibAOmega6Q5HC44.c1747
theorem hok1747 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 4, (some 4)⟩, ⟨28, (some 28), 4, none⟩, ⟨60, (some 60), 4, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] hc1747 = true := base_okH LibAOmega6Q5HC44.ok1747

def hc1749 : HCert := HCert.base LibAOmega6Q5HC44.c1749
theorem hok1749 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨28, (some 28), 4, (some 4)⟩, ⟨60, (some 60), 4, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] hc1749 = true := base_okH LibAOmega6Q5HC44.ok1749

def hc1751 : HCert := HCert.base LibAOmega6Q5HC44.c1751
theorem hok1751 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨28, (some 28), 5, none⟩, ⟨60, (some 60), 4, (some 4)⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] hc1751 = true := base_okH LibAOmega6Q5HC44.ok1751

def hc1753 : HCert := HCert.base LibAOmega6Q5HC44.c1753
theorem hok1753 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, (some 5)⟩, ⟨28, (some 28), 5, none⟩, ⟨60, (some 60), 5, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] hc1753 = true := base_okH LibAOmega6Q5HC44.ok1753

def hc1755 : HCert := HCert.base LibAOmega6Q5HC44.c1755
theorem hok1755 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 6, none⟩, ⟨28, (some 28), 5, (some 5)⟩, ⟨60, (some 60), 5, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] hc1755 = true := base_okH LibAOmega6Q5HC44.ok1755

def hc1757 : HCert := HCert.base LibAOmega6Q5HC44.c1757
theorem hok1757 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 6, none⟩, ⟨28, (some 28), 6, none⟩, ⟨60, (some 60), 5, (some 5)⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] hc1757 = true := base_okH LibAOmega6Q5HC44.ok1757

def hc1759 : HCert := HCert.base LibAOmega6Q5HC44.c1759
theorem hok1759 : checkH holes [⟨2, (some 2), 6, (some 6)⟩, ⟨4, (some 4), 6, none⟩, ⟨28, (some 28), 6, none⟩, ⟨60, (some 60), 6, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] hc1759 = true := base_okH LibAOmega6Q5HC44.ok1759

def hc1761 : HCert := HCert.base LibAOmega6Q5HC44.c1761
theorem hok1761 : checkH holes [⟨2, (some 2), 7, (some 7)⟩, ⟨4, (some 4), 6, none⟩, ⟨28, (some 28), 6, none⟩, ⟨60, (some 60), 6, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] hc1761 = true := base_okH LibAOmega6Q5HC44.ok1761

def hc1763 : HCert := HCert.base LibAOmega6Q5HC44.c1763
theorem hok1763 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 6, (some 6)⟩, ⟨28, (some 28), 6, none⟩, ⟨60, (some 60), 6, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] hc1763 = true := base_okH LibAOmega6Q5HC44.ok1763

def hc1764 : HCert := HCert.base LibAOmega6Q5HC45.c1764
theorem hok1764 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 7, none⟩, ⟨28, (some 28), 6, none⟩, ⟨60, (some 60), 6, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] hc1764 = true := base_okH LibAOmega6Q5HC45.ok1764

def hc1766 : HCert := HCert.base LibAOmega6Q5HC45.c1766
theorem hok1766 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨61, (some 65), 1, none⟩, ⟨30, none, 1, none⟩, ⟨31, none, 1, none⟩] hc1766 = true := base_okH LibAOmega6Q5HC45.ok1766

def hc1768 : HCert := HCert.base LibAOmega6Q5HC46.c1768
theorem hok1768 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨66, (some 66), 1, none⟩, ⟨30, none, 1, none⟩, ⟨31, none, 1, none⟩] hc1768 = true := base_okH LibAOmega6Q5HC46.ok1768

def hc1769 : HCert := HCert.base LibAOmega6Q5HC47.c1769
theorem hok1769 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨67, none, 1, none⟩, ⟨30, none, 1, none⟩, ⟨31, none, 1, none⟩] hc1769 = true := base_okH LibAOmega6Q5HC47.ok1769

def hc1771 : HCert := HCert.base LibAOmega6Q5HC47.c1771
theorem hok1771 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨29, (some 29), 1, none⟩, ⟨6, none, 1, none⟩, ⟨7, none, 1, none⟩, ⟨8, none, 1, none⟩] hc1771 = true := base_okH LibAOmega6Q5HC47.ok1771

def hc1777 : HCert := HCert.base LibAOmega6Q5HC47.c1777
theorem hok1777 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨31, (some 35), 1, none⟩, ⟨32, none, 1, none⟩, ⟨33, none, 1, none⟩] hc1777 = true := base_okH LibAOmega6Q5HC47.ok1777

def hc1783 : HCert := HCert.base LibAOmega6Q5HC47.c1783
theorem hok1783 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨37, (some 39), 1, none⟩, ⟨32, none, 1, none⟩, ⟨33, none, 1, none⟩] hc1783 = true := base_okH LibAOmega6Q5HC47.ok1783

def hc1788 : HCert := HCert.base LibAOmega6Q5HC47.c1788
theorem hok1788 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨40, (some 40), 1, none⟩, ⟨41, (some 41), 1, none⟩, ⟨42, none, 1, none⟩] hc1788 = true := base_okH LibAOmega6Q5HC47.ok1788

def hc1791 : HCert := HCert.base LibAOmega6Q5HC47.c1791
theorem hok1791 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨40, (some 40), 1, none⟩, ⟨42, none, 1, none⟩, ⟨43, (some 45), 1, none⟩] hc1791 = true := base_okH LibAOmega6Q5HC47.ok1791

def hc1793 : HCert := HCert.base LibAOmega6Q5HC47.c1793
theorem hok1793 : checkH holes [⟨2, (some 2), 1, (some 1)⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨40, (some 40), 1, none⟩, ⟨42, none, 1, none⟩, ⟨46, none, 1, none⟩] hc1793 = true := base_okH LibAOmega6Q5HC47.ok1793

def hc1795 : HCert := HCert.base LibAOmega6Q5HC47.c1795
theorem hok1795 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, (some 1)⟩, ⟨40, (some 40), 1, none⟩, ⟨42, none, 1, none⟩, ⟨46, none, 1, none⟩] hc1795 = true := base_okH LibAOmega6Q5HC47.ok1795

def hc1797 : HCert := HCert.base LibAOmega6Q5HC47.c1797
theorem hok1797 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨30, (some 30), 2, none⟩, ⟨40, (some 40), 1, none⟩, ⟨42, none, 1, none⟩, ⟨46, none, 1, none⟩] hc1797 = true := base_okH LibAOmega6Q5HC47.ok1797

def hc1799 : HCert := HCert.base LibAOmega6Q5HC47.c1799
theorem hok1799 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨30, (some 30), 2, none⟩, ⟨40, (some 40), 1, (some 1)⟩, ⟨42, none, 1, none⟩, ⟨46, none, 1, none⟩] hc1799 = true := base_okH LibAOmega6Q5HC47.ok1799

def hc1801 : HCert := HCert.base LibAOmega6Q5HC47.c1801
theorem hok1801 : checkH holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 2, none⟩, ⟨30, (some 30), 2, none⟩, ⟨40, (some 40), 2, none⟩, ⟨42, none, 1, none⟩, ⟨46, none, 1, none⟩] hc1801 = true := base_okH LibAOmega6Q5HC47.ok1801

def hc1803 : HCert := HCert.base LibAOmega6Q5HC47.c1803
theorem hok1803 : checkH holes [⟨2, (some 2), 3, (some 3)⟩, ⟨4, (some 4), 2, none⟩, ⟨30, (some 30), 2, none⟩, ⟨40, (some 40), 2, none⟩, ⟨42, none, 1, none⟩, ⟨46, none, 1, none⟩] hc1803 = true := base_okH LibAOmega6Q5HC47.ok1803

def hc1806 : HCert := HCert.base LibAOmega6Q5HC47.c1806
theorem hok1806 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 2, (some 2)⟩, ⟨40, (some 40), 2, none⟩, ⟨42, none, 1, none⟩, ⟨46, none, 1, none⟩] hc1806 = true := base_okH LibAOmega6Q5HC47.ok1806

def hc1808 : HCert := HCert.base LibAOmega6Q5HC47.c1808
theorem hok1808 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 3, (some 3)⟩, ⟨40, (some 40), 2, none⟩, ⟨42, none, 1, none⟩, ⟨46, none, 1, none⟩] hc1808 = true := base_okH LibAOmega6Q5HC47.ok1808

def hc1810 : HCert := HCert.base LibAOmega6Q5HC47.c1810
theorem hok1810 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 4, none⟩, ⟨40, (some 40), 2, (some 2)⟩, ⟨42, none, 1, none⟩, ⟨46, none, 1, none⟩] hc1810 = true := base_okH LibAOmega6Q5HC47.ok1810

def hc1812 : HCert := HCert.base LibAOmega6Q5HC47.c1812
theorem hok1812 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 4, none⟩, ⟨40, (some 40), 3, (some 3)⟩, ⟨42, none, 1, none⟩, ⟨46, none, 1, none⟩] hc1812 = true := base_okH LibAOmega6Q5HC47.ok1812

def hc1814 : HCert := HCert.base LibAOmega6Q5HC47.c1814
theorem hok1814 : checkH holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 4, none⟩, ⟨40, (some 40), 4, none⟩, ⟨42, none, 1, none⟩, ⟨46, none, 1, none⟩] hc1814 = true := base_okH LibAOmega6Q5HC47.ok1814

def hc1816 : HCert := HCert.base LibAOmega6Q5HC47.c1816
theorem hok1816 : checkH holes [⟨2, (some 2), 5, (some 5)⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 4, none⟩, ⟨40, (some 40), 4, none⟩, ⟨42, none, 1, none⟩, ⟨46, none, 1, none⟩] hc1816 = true := base_okH LibAOmega6Q5HC47.ok1816

def hc1818 : HCert := HCert.base LibAOmega6Q5HC47.c1818
theorem hok1818 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 4, (some 4)⟩, ⟨40, (some 40), 4, none⟩, ⟨42, none, 1, none⟩, ⟨46, none, 1, none⟩] hc1818 = true := base_okH LibAOmega6Q5HC47.ok1818

def hc1820 : HCert := HCert.base LibAOmega6Q5HC47.c1820
theorem hok1820 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 5, (some 5)⟩, ⟨40, (some 40), 4, none⟩, ⟨42, none, 1, none⟩, ⟨46, none, 1, none⟩] hc1820 = true := base_okH LibAOmega6Q5HC47.ok1820

def hc1822 : HCert := HCert.base LibAOmega6Q5HC47.c1822
theorem hok1822 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, none⟩, ⟨40, (some 40), 4, (some 4)⟩, ⟨42, none, 1, none⟩, ⟨46, none, 1, none⟩] hc1822 = true := base_okH LibAOmega6Q5HC47.ok1822

def hc1824 : HCert := HCert.base LibAOmega6Q5HC47.c1824
theorem hok1824 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, none⟩, ⟨40, (some 40), 5, (some 5)⟩, ⟨42, none, 1, none⟩, ⟨46, none, 1, none⟩] hc1824 = true := base_okH LibAOmega6Q5HC47.ok1824

def hc1826 : HCert := HCert.base LibAOmega6Q5HC47.c1826
theorem hok1826 : checkH holes [⟨2, (some 2), 6, (some 6)⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, none⟩, ⟨40, (some 40), 6, none⟩, ⟨42, none, 1, none⟩, ⟨46, none, 1, none⟩] hc1826 = true := base_okH LibAOmega6Q5HC47.ok1826

def hc1828 : HCert := HCert.base LibAOmega6Q5HC47.c1828
theorem hok1828 : checkH holes [⟨2, (some 2), 7, (some 7)⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, none⟩, ⟨40, (some 40), 6, none⟩, ⟨42, none, 1, none⟩, ⟨46, none, 1, none⟩] hc1828 = true := base_okH LibAOmega6Q5HC47.ok1828

def hc1831 : HCert := HCert.base LibAOmega6Q5HC47.c1831
theorem hok1831 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 6, (some 6)⟩, ⟨42, none, 1, none⟩, ⟨46, none, 1, none⟩] hc1831 = true := base_okH LibAOmega6Q5HC47.ok1831

def hc1833 : HCert := HCert.base LibAOmega6Q5HC47.c1833
theorem hok1833 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 7, (some 7)⟩, ⟨42, none, 1, none⟩, ⟨46, none, 1, none⟩] hc1833 = true := base_okH LibAOmega6Q5HC47.ok1833

def hc1837 : HCert := HCert.base LibAOmega6Q5HC47.c1837
theorem hok1837 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨42, (some 62), 1, none⟩, ⟨46, none, 1, none⟩] hc1837 = true := base_okH LibAOmega6Q5HC47.ok1837

def hc1840 : HCert := HCert.base LibAOmega6Q5HC47.c1840
theorem hok1840 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨63, (some 65), 1, none⟩, ⟨64, none, 1, none⟩] hc1840 = true := base_okH LibAOmega6Q5HC47.ok1840

def hc1843 : HCert := HCert.base LibAOmega6Q5HC47.c1843
theorem hok1843 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 82), 1, none⟩, ⟨67, (some 69), 1, none⟩] hc1843 = true := base_okH LibAOmega6Q5HC47.ok1843

def hc1849 : HCert := HCert.base LibAOmega6Q5HC47.c1849
theorem hok1849 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 1, (some 1)⟩, ⟨70, none, 1, none⟩] hc1849 = true := base_okH LibAOmega6Q5HC47.ok1849

def hc1851 : HCert := HCert.base LibAOmega6Q5HC47.c1851
theorem hok1851 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 2, (some 2)⟩, ⟨70, none, 1, none⟩] hc1851 = true := base_okH LibAOmega6Q5HC47.ok1851

def hc1853 : HCert := HCert.base LibAOmega6Q5HC47.c1853
theorem hok1853 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 3, (some 3)⟩, ⟨70, none, 1, none⟩] hc1853 = true := base_okH LibAOmega6Q5HC47.ok1853

def hc1855 : HCert := HCert.base LibAOmega6Q5HC47.c1855
theorem hok1855 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 4, (some 4)⟩, ⟨70, none, 1, none⟩] hc1855 = true := base_okH LibAOmega6Q5HC47.ok1855

def hc1857 : HCert := HCert.base LibAOmega6Q5HC47.c1857
theorem hok1857 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 5, (some 5)⟩, ⟨70, none, 1, none⟩] hc1857 = true := base_okH LibAOmega6Q5HC47.ok1857

def hc1859 : HCert := HCert.base LibAOmega6Q5HC47.c1859
theorem hok1859 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 6, (some 6)⟩, ⟨70, none, 1, none⟩] hc1859 = true := base_okH LibAOmega6Q5HC47.ok1859

def hc1861 : HCert := HCert.base LibAOmega6Q5HC47.c1861
theorem hok1861 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 7, (some 7)⟩, ⟨70, none, 1, none⟩] hc1861 = true := base_okH LibAOmega6Q5HC47.ok1861

def hc1863 : HCert := HCert.base LibAOmega6Q5HC47.c1863
theorem hok1863 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨70, (some 141), 1, none⟩] hc1863 = true := base_okH LibAOmega6Q5HC47.ok1863

def hc1865 : HCert := HCert.base LibAOmega6Q5HC47.c1865
theorem hok1865 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨142, (some 147), 1, none⟩] hc1865 = true := base_okH LibAOmega6Q5HC47.ok1865

def hc1867 : HCert := HCert.base LibAOmega6Q5HC47.c1867
theorem hok1867 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨148, (some 297), 1, none⟩] hc1867 = true := base_okH LibAOmega6Q5HC47.ok1867

def hc1869 : HCert := HCert.base LibAOmega6Q5HC47.c1869
theorem hok1869 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨298, (some 305), 1, none⟩] hc1869 = true := base_okH LibAOmega6Q5HC47.ok1869

def hc1871 : HCert := HCert.base LibAOmega6Q5HC47.c1871
theorem hok1871 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨306, (some 613), 1, none⟩] hc1871 = true := base_okH LibAOmega6Q5HC47.ok1871

def hc1873 : HCert := HCert.base LibAOmega6Q5HC47.c1873
theorem hok1873 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨614, (some 615), 1, none⟩] hc1873 = true := base_okH LibAOmega6Q5HC47.ok1873

def hc1875 : HCert := HCert.base LibAOmega6Q5HC47.c1875
theorem hok1875 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨616, (some 1233), 1, none⟩] hc1875 = true := base_okH LibAOmega6Q5HC47.ok1875

def hc1877 : HCert := HCert.base LibAOmega6Q5HC47.c1877
theorem hok1877 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨1234, (some 1235), 1, none⟩] hc1877 = true := base_okH LibAOmega6Q5HC47.ok1877

def hc1879 : HCert := HCert.base LibAOmega6Q5HC47.c1879
theorem hok1879 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨1236, (some 2473), 1, none⟩] hc1879 = true := base_okH LibAOmega6Q5HC47.ok1879

def hc1881 : HCert := HCert.base LibAOmega6Q5HC47.c1881
theorem hok1881 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨2474, (some 2475), 1, none⟩] hc1881 = true := base_okH LibAOmega6Q5HC47.ok1881

def hc1883 : HCert := HCert.base LibAOmega6Q5HC47.c1883
theorem hok1883 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨2476, (some 4953), 1, none⟩] hc1883 = true := base_okH LibAOmega6Q5HC47.ok1883

def hc1885 : HCert := HCert.base LibAOmega6Q5HC47.c1885
theorem hok1885 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨4954, (some 4955), 1, none⟩] hc1885 = true := base_okH LibAOmega6Q5HC47.ok1885

def hc1887 : HCert := HCert.base LibAOmega6Q5HC47.c1887
theorem hok1887 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨4956, (some 9913), 1, none⟩] hc1887 = true := base_okH LibAOmega6Q5HC47.ok1887

def hc1889 : HCert := HCert.base LibAOmega6Q5HC47.c1889
theorem hok1889 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨9914, (some 9921), 1, none⟩] hc1889 = true := base_okH LibAOmega6Q5HC47.ok1889

def hc1893 : HCert := HCert.base LibAOmega6Q5HC48.c1893
theorem hok1893 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨9922, (some 14882), 1, none⟩] hc1893 = true := base_okH LibAOmega6Q5HC48.ok1893

def hc1894 : HCert := HCert.base LibAOmega6Q5HC49.c1894
theorem hok1894 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨14883, (some 19842), 1, none⟩] hc1894 = true := base_okH LibAOmega6Q5HC49.ok1894

def hc1895 : HCert := HCert.base LibAOmega6Q5HC49.c1895
theorem hok1895 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨19843, (some 19845), 1, none⟩] hc1895 = true := base_okH LibAOmega6Q5HC49.ok1895

def hc1896 : HCert := HCert.base LibAOmega6Q5HC49.c1896
theorem hok1896 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨19846, none, 1, none⟩] hc1896 = true := base_okH LibAOmega6Q5HC49.ok1896

def hc1897 : HCert := HCert.base LibAOmega6Q5HC49.c1897
theorem hok1897 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨67, (some 69), 1, none⟩, ⟨70, none, 1, none⟩] hc1897 = true := base_okH LibAOmega6Q5HC49.ok1897

def hc1898 : HCert := HCert.base LibAOmega6Q5HC49.c1898
theorem hok1898 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨70, (some 72), 1, none⟩, ⟨70, none, 1, none⟩] hc1898 = true := base_okH LibAOmega6Q5HC49.ok1898

def hc1899 : HCert := HCert.base LibAOmega6Q5HC49.c1899
theorem hok1899 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨73, (some 74), 1, none⟩, ⟨70, none, 1, none⟩] hc1899 = true := base_okH LibAOmega6Q5HC49.ok1899

def hc1900 : HCert := HCert.base LibAOmega6Q5HC49.c1900
theorem hok1900 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨75, (some 82), 1, none⟩, ⟨70, none, 1, none⟩] hc1900 = true := base_okH LibAOmega6Q5HC49.ok1900

def hc1901 : HCert := HCert.base LibAOmega6Q5HC49.c1901
theorem hok1901 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨83, (some 85), 1, none⟩, ⟨46, none, 1, none⟩] hc1901 = true := base_okH LibAOmega6Q5HC49.ok1901

def hc1902 : HCert := HCert.base LibAOmega6Q5HC49.c1902
theorem hok1902 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨86, none, 1, none⟩, ⟨46, none, 1, none⟩] hc1902 = true := base_okH LibAOmega6Q5HC49.ok1902

def hc1904 : HCert := HCert.base LibAOmega6Q5HC49.c1904
theorem hok1904 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 7, (some 7)⟩, ⟨40, (some 40), 6, none⟩, ⟨42, none, 1, none⟩, ⟨46, none, 1, none⟩] hc1904 = true := base_okH LibAOmega6Q5HC49.ok1904

def hc1906 : HCert := HCert.base LibAOmega6Q5HC49.c1906
theorem hok1906 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 6, (some 6)⟩, ⟨42, none, 1, none⟩, ⟨46, none, 1, none⟩] hc1906 = true := base_okH LibAOmega6Q5HC49.ok1906

def hc1908 : HCert := HCert.base LibAOmega6Q5HC49.c1908
theorem hok1908 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 7, (some 7)⟩, ⟨42, none, 1, none⟩, ⟨46, none, 1, none⟩] hc1908 = true := base_okH LibAOmega6Q5HC49.ok1908

def hc1912 : HCert := HCert.base LibAOmega6Q5HC49.c1912
theorem hok1912 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨42, (some 62), 1, none⟩, ⟨46, none, 1, none⟩] hc1912 = true := base_okH LibAOmega6Q5HC49.ok1912

def hc1915 : HCert := HCert.base LibAOmega6Q5HC49.c1915
theorem hok1915 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨63, (some 65), 1, none⟩, ⟨64, none, 1, none⟩] hc1915 = true := base_okH LibAOmega6Q5HC49.ok1915

def hc1918 : HCert := HCert.base LibAOmega6Q5HC49.c1918
theorem hok1918 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 82), 1, none⟩, ⟨67, (some 69), 1, none⟩] hc1918 = true := base_okH LibAOmega6Q5HC49.ok1918

def hc1924 : HCert := HCert.base LibAOmega6Q5HC49.c1924
theorem hok1924 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 1, (some 1)⟩, ⟨70, none, 1, none⟩] hc1924 = true := base_okH LibAOmega6Q5HC49.ok1924

def hc1926 : HCert := HCert.base LibAOmega6Q5HC49.c1926
theorem hok1926 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 2, (some 2)⟩, ⟨70, none, 1, none⟩] hc1926 = true := base_okH LibAOmega6Q5HC49.ok1926

def hc1928 : HCert := HCert.base LibAOmega6Q5HC49.c1928
theorem hok1928 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 3, (some 3)⟩, ⟨70, none, 1, none⟩] hc1928 = true := base_okH LibAOmega6Q5HC49.ok1928

def hc1930 : HCert := HCert.base LibAOmega6Q5HC49.c1930
theorem hok1930 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 4, (some 4)⟩, ⟨70, none, 1, none⟩] hc1930 = true := base_okH LibAOmega6Q5HC49.ok1930

def hc1932 : HCert := HCert.base LibAOmega6Q5HC49.c1932
theorem hok1932 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 5, (some 5)⟩, ⟨70, none, 1, none⟩] hc1932 = true := base_okH LibAOmega6Q5HC49.ok1932

def hc1934 : HCert := HCert.base LibAOmega6Q5HC49.c1934
theorem hok1934 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 6, (some 6)⟩, ⟨70, none, 1, none⟩] hc1934 = true := base_okH LibAOmega6Q5HC49.ok1934

def hc1936 : HCert := HCert.base LibAOmega6Q5HC49.c1936
theorem hok1936 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 7, (some 7)⟩, ⟨70, none, 1, none⟩] hc1936 = true := base_okH LibAOmega6Q5HC49.ok1936

def hc1938 : HCert := HCert.base LibAOmega6Q5HC49.c1938
theorem hok1938 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨70, (some 141), 1, none⟩] hc1938 = true := base_okH LibAOmega6Q5HC49.ok1938

def hc1940 : HCert := HCert.base LibAOmega6Q5HC49.c1940
theorem hok1940 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨142, (some 147), 1, none⟩] hc1940 = true := base_okH LibAOmega6Q5HC49.ok1940

def hc1942 : HCert := HCert.base LibAOmega6Q5HC49.c1942
theorem hok1942 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨148, (some 297), 1, none⟩] hc1942 = true := base_okH LibAOmega6Q5HC49.ok1942

def hc1944 : HCert := HCert.base LibAOmega6Q5HC49.c1944
theorem hok1944 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨298, (some 305), 1, none⟩] hc1944 = true := base_okH LibAOmega6Q5HC49.ok1944

def hc1946 : HCert := HCert.base LibAOmega6Q5HC49.c1946
theorem hok1946 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨306, (some 613), 1, none⟩] hc1946 = true := base_okH LibAOmega6Q5HC49.ok1946

def hc1948 : HCert := HCert.base LibAOmega6Q5HC49.c1948
theorem hok1948 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨614, (some 615), 1, none⟩] hc1948 = true := base_okH LibAOmega6Q5HC49.ok1948

def hc1950 : HCert := HCert.base LibAOmega6Q5HC49.c1950
theorem hok1950 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨616, (some 1233), 1, none⟩] hc1950 = true := base_okH LibAOmega6Q5HC49.ok1950

def hc1952 : HCert := HCert.base LibAOmega6Q5HC49.c1952
theorem hok1952 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨1234, (some 1235), 1, none⟩] hc1952 = true := base_okH LibAOmega6Q5HC49.ok1952

def hc1954 : HCert := HCert.base LibAOmega6Q5HC49.c1954
theorem hok1954 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨1236, (some 2473), 1, none⟩] hc1954 = true := base_okH LibAOmega6Q5HC49.ok1954

def hc1956 : HCert := HCert.base LibAOmega6Q5HC49.c1956
theorem hok1956 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨2474, (some 2475), 1, none⟩] hc1956 = true := base_okH LibAOmega6Q5HC49.ok1956

def hc1958 : HCert := HCert.base LibAOmega6Q5HC49.c1958
theorem hok1958 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨2476, (some 4953), 1, none⟩] hc1958 = true := base_okH LibAOmega6Q5HC49.ok1958

def hc1960 : HCert := HCert.base LibAOmega6Q5HC49.c1960
theorem hok1960 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨4954, (some 4955), 1, none⟩] hc1960 = true := base_okH LibAOmega6Q5HC49.ok1960

def hc1962 : HCert := HCert.base LibAOmega6Q5HC49.c1962
theorem hok1962 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨4956, (some 9913), 1, none⟩] hc1962 = true := base_okH LibAOmega6Q5HC49.ok1962

def hc1964 : HCert := HCert.base LibAOmega6Q5HC49.c1964
theorem hok1964 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨9914, (some 9921), 1, none⟩] hc1964 = true := base_okH LibAOmega6Q5HC49.ok1964

def hc1968 : HCert := HCert.base LibAOmega6Q5HC50.c1968
theorem hok1968 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨9922, (some 14882), 1, none⟩] hc1968 = true := base_okH LibAOmega6Q5HC50.ok1968

def hc1969 : HCert := HCert.base LibAOmega6Q5HC51.c1969
theorem hok1969 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨14883, (some 19842), 1, none⟩] hc1969 = true := base_okH LibAOmega6Q5HC51.ok1969

def hc1970 : HCert := HCert.base LibAOmega6Q5HC51.c1970
theorem hok1970 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨19843, (some 19845), 1, none⟩] hc1970 = true := base_okH LibAOmega6Q5HC51.ok1970

def hc1971 : HCert := HCert.base LibAOmega6Q5HC51.c1971
theorem hok1971 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨19846, none, 1, none⟩] hc1971 = true := base_okH LibAOmega6Q5HC51.ok1971

def hc1972 : HCert := HCert.base LibAOmega6Q5HC51.c1972
theorem hok1972 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨67, (some 69), 1, none⟩, ⟨70, none, 1, none⟩] hc1972 = true := base_okH LibAOmega6Q5HC51.ok1972

def hc1973 : HCert := HCert.base LibAOmega6Q5HC51.c1973
theorem hok1973 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨70, (some 72), 1, none⟩, ⟨70, none, 1, none⟩] hc1973 = true := base_okH LibAOmega6Q5HC51.ok1973

def hc1974 : HCert := HCert.base LibAOmega6Q5HC51.c1974
theorem hok1974 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨73, (some 74), 1, none⟩, ⟨70, none, 1, none⟩] hc1974 = true := base_okH LibAOmega6Q5HC51.ok1974

def hc1975 : HCert := HCert.base LibAOmega6Q5HC51.c1975
theorem hok1975 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨75, (some 82), 1, none⟩, ⟨70, none, 1, none⟩] hc1975 = true := base_okH LibAOmega6Q5HC51.ok1975

def hc1976 : HCert := HCert.base LibAOmega6Q5HC51.c1976
theorem hok1976 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨83, (some 85), 1, none⟩, ⟨46, none, 1, none⟩] hc1976 = true := base_okH LibAOmega6Q5HC51.ok1976

def hc1977 : HCert := HCert.base LibAOmega6Q5HC51.c1977
theorem hok1977 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨86, none, 1, none⟩, ⟨46, none, 1, none⟩] hc1977 = true := base_okH LibAOmega6Q5HC51.ok1977

def hc1978 : HCert := HCert.base LibAOmega6Q5HC52.c1978
theorem hok1978 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 3, none⟩, ⟨30, (some 30), 2, none⟩, ⟨40, (some 40), 2, none⟩, ⟨42, none, 1, none⟩, ⟨46, none, 1, none⟩] hc1978 = true := base_okH LibAOmega6Q5HC52.ok1978

def hc1980 : HCert := HCert.base LibAOmega6Q5HC52.c1980
theorem hok1980 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨41, (some 41), 1, none⟩, ⟨32, none, 1, none⟩, ⟨33, none, 1, none⟩] hc1980 = true := base_okH LibAOmega6Q5HC52.ok1980

def hc1986 : HCert := HCert.base LibAOmega6Q5HC52.c1986
theorem hok1986 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨43, (some 45), 1, none⟩, ⟨32, none, 1, none⟩, ⟨33, none, 1, none⟩] hc1986 = true := base_okH LibAOmega6Q5HC52.ok1986

def hc1988 : HCert := HCert.base LibAOmega6Q5HC53.c1988
theorem hok1988 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨46, (some 46), 1, none⟩, ⟨32, none, 1, none⟩, ⟨33, none, 1, none⟩] hc1988 = true := base_okH LibAOmega6Q5HC53.ok1988

def hc1990 : HCert := HCert.base LibAOmega6Q5HC53.c1990
theorem hok1990 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨47, (some 51), 1, none⟩, ⟨32, none, 1, none⟩, ⟨33, none, 1, none⟩] hc1990 = true := base_okH LibAOmega6Q5HC53.ok1990

def hc1996 : HCert := HCert.base LibAOmega6Q5HC53.c1996
theorem hok1996 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨53, (some 57), 1, none⟩, ⟨32, none, 1, none⟩, ⟨33, none, 1, none⟩] hc1996 = true := base_okH LibAOmega6Q5HC53.ok1996

def hc1998 : HCert := HCert.base LibAOmega6Q5HC53.c1998
theorem hok1998 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨58, (some 58), 1, none⟩, ⟨32, none, 1, none⟩, ⟨33, none, 1, none⟩] hc1998 = true := base_okH LibAOmega6Q5HC53.ok1998

def hc2000 : HCert := HCert.base LibAOmega6Q5HC53.c2000
theorem hok2000 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨59, (some 59), 1, none⟩, ⟨32, none, 1, none⟩, ⟨33, none, 1, none⟩] hc2000 = true := base_okH LibAOmega6Q5HC53.ok2000

def hc2005 : HCert := HCert.base LibAOmega6Q5HC53.c2005
theorem hok2005 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨61, (some 65), 1, none⟩, ⟨62, none, 1, none⟩] hc2005 = true := base_okH LibAOmega6Q5HC53.ok2005

def hc2008 : HCert := HCert.base LibAOmega6Q5HC53.c2008
theorem hok2008 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨66, none, 1, none⟩, ⟨67, (some 69), 1, none⟩] hc2008 = true := base_okH LibAOmega6Q5HC53.ok2008

def hc2010 : HCert := HCert.base LibAOmega6Q5HC53.c2010
theorem hok2010 : checkH holes [⟨2, (some 2), 1, (some 1)⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] hc2010 = true := base_okH LibAOmega6Q5HC53.ok2010

def hc2012 : HCert := HCert.base LibAOmega6Q5HC53.c2012
theorem hok2012 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, (some 1)⟩, ⟨60, (some 60), 1, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] hc2012 = true := base_okH LibAOmega6Q5HC53.ok2012

def hc2014 : HCert := HCert.base LibAOmega6Q5HC53.c2014
theorem hok2014 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨30, (some 30), 2, none⟩, ⟨60, (some 60), 1, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] hc2014 = true := base_okH LibAOmega6Q5HC53.ok2014

def hc2016 : HCert := HCert.base LibAOmega6Q5HC54.c2016
theorem hok2016 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨30, (some 30), 2, none⟩, ⟨60, (some 60), 1, (some 1)⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] hc2016 = true := base_okH LibAOmega6Q5HC54.ok2016

def hc2018 : HCert := HCert.base LibAOmega6Q5HC54.c2018
theorem hok2018 : checkH holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 2, none⟩, ⟨30, (some 30), 2, none⟩, ⟨60, (some 60), 2, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] hc2018 = true := base_okH LibAOmega6Q5HC54.ok2018

def hc2020 : HCert := HCert.base LibAOmega6Q5HC54.c2020
theorem hok2020 : checkH holes [⟨2, (some 2), 3, (some 3)⟩, ⟨4, (some 4), 2, none⟩, ⟨30, (some 30), 2, none⟩, ⟨60, (some 60), 2, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] hc2020 = true := base_okH LibAOmega6Q5HC54.ok2020

def hc2022 : HCert := HCert.base LibAOmega6Q5HC54.c2022
theorem hok2022 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 2, none⟩, ⟨60, (some 60), 2, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] hc2022 = true := base_okH LibAOmega6Q5HC54.ok2022

def hc2024 : HCert := HCert.base LibAOmega6Q5HC54.c2024
theorem hok2024 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 3, (some 3)⟩, ⟨30, (some 30), 2, none⟩, ⟨60, (some 60), 2, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] hc2024 = true := base_okH LibAOmega6Q5HC54.ok2024

def hc2026 : HCert := HCert.base LibAOmega6Q5HC54.c2026
theorem hok2026 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨30, (some 30), 2, (some 2)⟩, ⟨60, (some 60), 2, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] hc2026 = true := base_okH LibAOmega6Q5HC54.ok2026

def hc2027 : HCert := HCert.base LibAOmega6Q5HC55.c2027
theorem hok2027 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨30, (some 30), 3, none⟩, ⟨60, (some 60), 2, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] hc2027 = true := base_okH LibAOmega6Q5HC55.ok2027

def hc2028 : HCert := HCert.base LibAOmega6Q5HC56.c2028
theorem hok2028 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨61, none, 1, none⟩, ⟨32, none, 1, none⟩, ⟨33, none, 1, none⟩] hc2028 = true := base_okH LibAOmega6Q5HC56.ok2028

def hc2030 : HCert := HCert.base LibAOmega6Q5HC56.c2030
theorem hok2030 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨31, (some 35), 1, none⟩, ⟨6, none, 1, none⟩, ⟨7, none, 1, none⟩, ⟨8, none, 1, none⟩] hc2030 = true := base_okH LibAOmega6Q5HC56.ok2030

def hc2036 : HCert := HCert.base LibAOmega6Q5HC57.c2036
theorem hok2036 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨37, none, 1, none⟩, ⟨6, none, 1, none⟩, ⟨7, none, 1, none⟩, ⟨8, none, 1, none⟩] hc2036 = true := base_okH LibAOmega6Q5HC57.ok2036

def hc75 : HCert := HCert.hole
theorem hok75 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨73, none, 1, none⟩, ⟨74, none, 1, none⟩] hc75 = true := hole_okH (by decide)

def hc97 : HCert := HCert.hole
theorem hok97 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨100, (some 100), 1, none⟩, ⟨101, none, 1, none⟩, ⟨102, none, 1, none⟩] hc97 = true := hole_okH (by decide)

def hc103 : HCert := HCert.hole
theorem hok103 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨102, (some 102), 1, none⟩, ⟨103, none, 1, none⟩, ⟨104, none, 1, none⟩] hc103 = true := hole_okH (by decide)

def hc109 : HCert := HCert.hole
theorem hok109 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨106, (some 106), 1, none⟩, ⟨107, none, 1, none⟩, ⟨108, none, 1, none⟩] hc109 = true := hole_okH (by decide)

def hc115 : HCert := HCert.hole
theorem hok115 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨108, (some 108), 1, none⟩, ⟨109, none, 1, none⟩, ⟨110, none, 1, none⟩] hc115 = true := hole_okH (by decide)

def hc121 : HCert := HCert.hole
theorem hok121 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨112, (some 112), 1, none⟩, ⟨113, none, 1, none⟩, ⟨114, none, 1, none⟩] hc121 = true := hole_okH (by decide)

def hc127 : HCert := HCert.hole
theorem hok127 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨126, (some 126), 1, none⟩, ⟨127, none, 1, none⟩, ⟨128, none, 1, none⟩] hc127 = true := hole_okH (by decide)

def hc133 : HCert := HCert.hole
theorem hok133 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨130, (some 130), 1, none⟩, ⟨131, none, 1, none⟩, ⟨132, none, 1, none⟩] hc133 = true := hole_okH (by decide)

def hc139 : HCert := HCert.hole
theorem hok139 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨137, none, 1, none⟩, ⟨138, none, 1, none⟩] hc139 = true := hole_okH (by decide)

def hc145 : HCert := HCert.hole
theorem hok145 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨139, none, 1, none⟩, ⟨140, none, 1, none⟩] hc145 = true := hole_okH (by decide)

def hc151 : HCert := HCert.hole
theorem hok151 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨148, (some 148), 1, none⟩, ⟨149, none, 1, none⟩, ⟨150, none, 1, none⟩] hc151 = true := hole_okH (by decide)

def hc157 : HCert := HCert.hole
theorem hok157 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨151, none, 1, none⟩, ⟨152, none, 1, none⟩] hc157 = true := hole_okH (by decide)

def hc163 : HCert := HCert.hole
theorem hok163 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨156, (some 156), 1, none⟩, ⟨157, none, 1, none⟩, ⟨158, none, 1, none⟩] hc163 = true := hole_okH (by decide)

def hc169 : HCert := HCert.hole
theorem hok169 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨163, none, 1, none⟩, ⟨164, none, 1, none⟩] hc169 = true := hole_okH (by decide)

def hc175 : HCert := HCert.hole
theorem hok175 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨167, none, 1, none⟩, ⟨168, none, 1, none⟩] hc175 = true := hole_okH (by decide)

def hc181 : HCert := HCert.hole
theorem hok181 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨173, none, 1, none⟩, ⟨174, none, 1, none⟩] hc181 = true := hole_okH (by decide)

def hc187 : HCert := HCert.hole
theorem hok187 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨178, (some 178), 1, none⟩, ⟨179, none, 1, none⟩, ⟨180, none, 1, none⟩] hc187 = true := hole_okH (by decide)

def hc193 : HCert := HCert.hole
theorem hok193 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨180, (some 180), 1, none⟩, ⟨181, none, 1, none⟩, ⟨182, none, 1, none⟩] hc193 = true := hole_okH (by decide)

def hc359 : HCert := HCert.hole
theorem hok359 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨196, (some 196), 1, none⟩, ⟨197, none, 1, none⟩, ⟨198, none, 1, none⟩] hc359 = true := hole_okH (by decide)

def hc461 : HCert := HCert.hole
theorem hok461 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨40, (some 40), 1, none⟩, ⟨41, none, 1, none⟩, ⟨42, none, 1, none⟩] hc461 = true := hole_okH (by decide)

def hc467 : HCert := HCert.hole
theorem hok467 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨42, (some 42), 1, none⟩, ⟨43, none, 1, none⟩, ⟨44, none, 1, none⟩] hc467 = true := hole_okH (by decide)

def hc473 : HCert := HCert.hole
theorem hok473 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨46, (some 46), 1, none⟩, ⟨47, none, 1, none⟩, ⟨48, none, 1, none⟩] hc473 = true := hole_okH (by decide)

def hc479 : HCert := HCert.hole
theorem hok479 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨53, none, 1, none⟩, ⟨54, none, 1, none⟩] hc479 = true := hole_okH (by decide)

def hc489 : HCert := HCert.hole
theorem hok489 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨61, none, 1, none⟩, ⟨62, none, 1, none⟩] hc489 = true := hole_okH (by decide)

def hc499 : HCert := HCert.hole
theorem hok499 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨70, (some 70), 1, none⟩, ⟨71, none, 1, none⟩, ⟨72, none, 1, none⟩] hc499 = true := hole_okH (by decide)

def hc559 : HCert := HCert.hole
theorem hok559 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨23, none, 1, none⟩, ⟨24, none, 1, none⟩] hc559 = true := hole_okH (by decide)

def hc590 : HCert := HCert.hole
theorem hok590 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨40, (some 40), 1, none⟩, ⟨41, none, 1, none⟩, ⟨42, none, 1, none⟩] hc590 = true := hole_okH (by decide)

def hc672 : HCert := HCert.hole
theorem hok672 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨137, none, 1, none⟩, ⟨138, none, 1, none⟩] hc672 = true := hole_okH (by decide)

def hc678 : HCert := HCert.hole
theorem hok678 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨139, none, 1, none⟩, ⟨140, none, 1, none⟩] hc678 = true := hole_okH (by decide)

def hc684 : HCert := HCert.hole
theorem hok684 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨148, (some 148), 1, none⟩, ⟨149, none, 1, none⟩, ⟨150, none, 1, none⟩] hc684 = true := hole_okH (by decide)

def hc690 : HCert := HCert.hole
theorem hok690 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨151, none, 1, none⟩, ⟨152, none, 1, none⟩] hc690 = true := hole_okH (by decide)

def hc696 : HCert := HCert.hole
theorem hok696 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨156, (some 156), 1, none⟩, ⟨157, none, 1, none⟩, ⟨158, none, 1, none⟩] hc696 = true := hole_okH (by decide)

def hc702 : HCert := HCert.hole
theorem hok702 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨163, none, 1, none⟩, ⟨164, none, 1, none⟩] hc702 = true := hole_okH (by decide)

def hc708 : HCert := HCert.hole
theorem hok708 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨167, none, 1, none⟩, ⟨168, none, 1, none⟩] hc708 = true := hole_okH (by decide)

def hc714 : HCert := HCert.hole
theorem hok714 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨173, none, 1, none⟩, ⟨174, none, 1, none⟩] hc714 = true := hole_okH (by decide)

def hc720 : HCert := HCert.hole
theorem hok720 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨178, (some 178), 1, none⟩, ⟨179, none, 1, none⟩, ⟨180, none, 1, none⟩] hc720 = true := hole_okH (by decide)

def hc726 : HCert := HCert.hole
theorem hok726 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨180, (some 180), 1, none⟩, ⟨181, none, 1, none⟩, ⟨182, none, 1, none⟩] hc726 = true := hole_okH (by decide)

def hc732 : HCert := HCert.hole
theorem hok732 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨191, none, 1, none⟩, ⟨192, none, 1, none⟩] hc732 = true := hole_okH (by decide)

def hc738 : HCert := HCert.hole
theorem hok738 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨192, (some 192), 1, none⟩, ⟨193, none, 1, none⟩, ⟨194, none, 1, none⟩] hc738 = true := hole_okH (by decide)

def hc744 : HCert := HCert.hole
theorem hok744 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨196, (some 196), 1, none⟩, ⟨197, none, 1, none⟩, ⟨198, none, 1, none⟩] hc744 = true := hole_okH (by decide)

def hc750 : HCert := HCert.hole
theorem hok750 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨198, (some 198), 1, none⟩, ⟨199, none, 1, none⟩, ⟨200, none, 1, none⟩] hc750 = true := hole_okH (by decide)

def hc755 : HCert := HCert.hole
theorem hok755 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨200, none, 1, none⟩, ⟨201, none, 1, none⟩, ⟨202, none, 1, none⟩] hc755 = true := hole_okH (by decide)

def hc921 : HCert := HCert.hole
theorem hok921 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨96, (some 96), 1, none⟩, ⟨97, none, 1, none⟩, ⟨98, none, 1, none⟩] hc921 = true := hole_okH (by decide)

def hc927 : HCert := HCert.hole
theorem hok927 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨100, (some 100), 1, none⟩, ⟨101, none, 1, none⟩, ⟨102, none, 1, none⟩] hc927 = true := hole_okH (by decide)

def hc933 : HCert := HCert.hole
theorem hok933 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨102, (some 102), 1, none⟩, ⟨103, none, 1, none⟩, ⟨104, none, 1, none⟩] hc933 = true := hole_okH (by decide)

def hc939 : HCert := HCert.hole
theorem hok939 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨106, (some 106), 1, none⟩, ⟨107, none, 1, none⟩, ⟨108, none, 1, none⟩] hc939 = true := hole_okH (by decide)

def hc945 : HCert := HCert.hole
theorem hok945 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨108, (some 108), 1, none⟩, ⟨109, none, 1, none⟩, ⟨110, none, 1, none⟩] hc945 = true := hole_okH (by decide)

def hc951 : HCert := HCert.hole
theorem hok951 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨112, (some 112), 1, none⟩, ⟨113, none, 1, none⟩, ⟨114, none, 1, none⟩] hc951 = true := hole_okH (by decide)

def hc957 : HCert := HCert.hole
theorem hok957 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨126, (some 126), 1, none⟩, ⟨127, none, 1, none⟩, ⟨128, none, 1, none⟩] hc957 = true := hole_okH (by decide)

def hc963 : HCert := HCert.hole
theorem hok963 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨130, (some 130), 1, none⟩, ⟨131, none, 1, none⟩, ⟨132, none, 1, none⟩] hc963 = true := hole_okH (by decide)

def hc969 : HCert := HCert.hole
theorem hok969 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨137, none, 1, none⟩, ⟨138, none, 1, none⟩] hc969 = true := hole_okH (by decide)

def hc975 : HCert := HCert.hole
theorem hok975 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨139, none, 1, none⟩, ⟨140, none, 1, none⟩] hc975 = true := hole_okH (by decide)

def hc981 : HCert := HCert.hole
theorem hok981 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨148, (some 148), 1, none⟩, ⟨149, none, 1, none⟩, ⟨150, none, 1, none⟩] hc981 = true := hole_okH (by decide)

def hc987 : HCert := HCert.hole
theorem hok987 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨151, none, 1, none⟩, ⟨152, none, 1, none⟩] hc987 = true := hole_okH (by decide)

def hc1100 : HCert := HCert.hole
theorem hok1100 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨163, none, 1, none⟩, ⟨164, none, 1, none⟩] hc1100 = true := hole_okH (by decide)

def hc1106 : HCert := HCert.hole
theorem hok1106 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨167, none, 1, none⟩, ⟨168, none, 1, none⟩] hc1106 = true := hole_okH (by decide)

def hc1185 : HCert := HCert.hole
theorem hok1185 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨191, none, 1, none⟩, ⟨192, none, 1, none⟩] hc1185 = true := hole_okH (by decide)

def hc1342 : HCert := HCert.hole
theorem hok1342 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨53, none, 1, none⟩, ⟨54, none, 1, none⟩] hc1342 = true := hole_okH (by decide)

def hc1348 : HCert := HCert.hole
theorem hok1348 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨58, (some 58), 1, none⟩, ⟨59, none, 1, none⟩, ⟨60, none, 1, none⟩] hc1348 = true := hole_okH (by decide)

def hc1354 : HCert := HCert.hole
theorem hok1354 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨61, none, 1, none⟩, ⟨62, none, 1, none⟩] hc1354 = true := hole_okH (by decide)

def hc1360 : HCert := HCert.hole
theorem hok1360 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨66, (some 66), 1, none⟩, ⟨67, none, 1, none⟩, ⟨68, none, 1, none⟩] hc1360 = true := hole_okH (by decide)

def hc1547 : HCert := HCert.hole
theorem hok1547 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨78, (some 78), 1, none⟩, ⟨79, none, 1, none⟩, ⟨80, none, 1, none⟩] hc1547 = true := hole_okH (by decide)

def hc1553 : HCert := HCert.hole
theorem hok1553 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨82, (some 82), 1, none⟩, ⟨83, none, 1, none⟩, ⟨84, none, 1, none⟩] hc1553 = true := hole_okH (by decide)

def hc1559 : HCert := HCert.hole
theorem hok1559 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨88, (some 88), 1, none⟩, ⟨89, none, 1, none⟩, ⟨90, none, 1, none⟩] hc1559 = true := hole_okH (by decide)

def hc1565 : HCert := HCert.hole
theorem hok1565 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨96, (some 96), 1, none⟩, ⟨97, none, 1, none⟩, ⟨98, none, 1, none⟩] hc1565 = true := hole_okH (by decide)

def hc1578 : HCert := HCert.hole
theorem hok1578 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨31, none, 1, none⟩, ⟨32, none, 1, none⟩] hc1578 = true := hole_okH (by decide)

def hc1584 : HCert := HCert.hole
theorem hok1584 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨37, none, 1, none⟩, ⟨38, none, 1, none⟩] hc1584 = true := hole_okH (by decide)

def hc1590 : HCert := HCert.hole
theorem hok1590 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨40, (some 40), 1, none⟩, ⟨41, none, 1, none⟩, ⟨42, none, 1, none⟩] hc1590 = true := hole_okH (by decide)

def hc1697 : HCert := HCert.hole
theorem hok1697 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨46, (some 46), 1, none⟩, ⟨47, none, 1, none⟩, ⟨48, none, 1, none⟩] hc1697 = true := hole_okH (by decide)

def hc1703 : HCert := HCert.hole
theorem hok1703 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨53, none, 1, none⟩, ⟨54, none, 1, none⟩] hc1703 = true := hole_okH (by decide)

def hc1781 : HCert := HCert.hole
theorem hok1781 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨37, none, 1, none⟩, ⟨38, none, 1, none⟩] hc1781 = true := hole_okH (by decide)

def hc1984 : HCert := HCert.hole
theorem hok1984 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨42, (some 42), 1, none⟩, ⟨43, none, 1, none⟩, ⟨44, none, 1, none⟩] hc1984 = true := hole_okH (by decide)

def hc1994 : HCert := HCert.hole
theorem hok1994 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨53, none, 1, none⟩, ⟨54, none, 1, none⟩] hc1994 = true := hole_okH (by decide)

def hc2035 : HCert := HCert.hole
theorem hok2035 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨37, none, 1, none⟩, ⟨38, none, 1, none⟩, ⟨39, none, 1, none⟩] hc2035 = true := hole_okH (by decide)

def hc74 : HCert := HCert.tight 4 hc75
theorem hok74 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨73, none, 1, none⟩, ⟨13, none, 1, none⟩] hc74 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨73, none, 1, none⟩, ⟨13, none, 1, none⟩] 4 hc75 (by decide) hok75

def hc73 : HCert := HCert.tight 3 hc74
theorem hok73 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc73 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 hc74 (by decide) hok74

def hc96 : HCert := HCert.tight 4 hc97
theorem hok96 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨100, (some 100), 1, none⟩, ⟨101, none, 1, none⟩, ⟨13, none, 1, none⟩] hc96 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨100, (some 100), 1, none⟩, ⟨101, none, 1, none⟩, ⟨13, none, 1, none⟩] 4 hc97 (by decide) hok97

def hc95 : HCert := HCert.tight 3 hc96
theorem hok95 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨100, (some 100), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc95 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨100, (some 100), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 hc96 (by decide) hok96

def hc102 : HCert := HCert.tight 4 hc103
theorem hok102 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨102, (some 102), 1, none⟩, ⟨103, none, 1, none⟩, ⟨13, none, 1, none⟩] hc102 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨102, (some 102), 1, none⟩, ⟨103, none, 1, none⟩, ⟨13, none, 1, none⟩] 4 hc103 (by decide) hok103

def hc101 : HCert := HCert.tight 3 hc102
theorem hok101 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨102, (some 102), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc101 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨102, (some 102), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 hc102 (by decide) hok102

def hc108 : HCert := HCert.tight 4 hc109
theorem hok108 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨106, (some 106), 1, none⟩, ⟨107, none, 1, none⟩, ⟨13, none, 1, none⟩] hc108 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨106, (some 106), 1, none⟩, ⟨107, none, 1, none⟩, ⟨13, none, 1, none⟩] 4 hc109 (by decide) hok109

def hc107 : HCert := HCert.tight 3 hc108
theorem hok107 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨106, (some 106), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc107 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨106, (some 106), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 hc108 (by decide) hok108

def hc114 : HCert := HCert.tight 4 hc115
theorem hok114 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨108, (some 108), 1, none⟩, ⟨109, none, 1, none⟩, ⟨13, none, 1, none⟩] hc114 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨108, (some 108), 1, none⟩, ⟨109, none, 1, none⟩, ⟨13, none, 1, none⟩] 4 hc115 (by decide) hok115

def hc113 : HCert := HCert.tight 3 hc114
theorem hok113 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨108, (some 108), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc113 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨108, (some 108), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 hc114 (by decide) hok114

def hc120 : HCert := HCert.tight 4 hc121
theorem hok120 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨112, (some 112), 1, none⟩, ⟨113, none, 1, none⟩, ⟨13, none, 1, none⟩] hc120 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨112, (some 112), 1, none⟩, ⟨113, none, 1, none⟩, ⟨13, none, 1, none⟩] 4 hc121 (by decide) hok121

def hc119 : HCert := HCert.tight 3 hc120
theorem hok119 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨112, (some 112), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc119 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨112, (some 112), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 hc120 (by decide) hok120

def hc126 : HCert := HCert.tight 4 hc127
theorem hok126 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨126, (some 126), 1, none⟩, ⟨127, none, 1, none⟩, ⟨13, none, 1, none⟩] hc126 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨126, (some 126), 1, none⟩, ⟨127, none, 1, none⟩, ⟨13, none, 1, none⟩] 4 hc127 (by decide) hok127

def hc125 : HCert := HCert.tight 3 hc126
theorem hok125 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨126, (some 126), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc125 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨126, (some 126), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 hc126 (by decide) hok126

def hc132 : HCert := HCert.tight 4 hc133
theorem hok132 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨130, (some 130), 1, none⟩, ⟨131, none, 1, none⟩, ⟨13, none, 1, none⟩] hc132 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨130, (some 130), 1, none⟩, ⟨131, none, 1, none⟩, ⟨13, none, 1, none⟩] 4 hc133 (by decide) hok133

def hc131 : HCert := HCert.tight 3 hc132
theorem hok131 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨130, (some 130), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc131 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨130, (some 130), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 hc132 (by decide) hok132

def hc138 : HCert := HCert.tight 4 hc139
theorem hok138 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨137, none, 1, none⟩, ⟨13, none, 1, none⟩] hc138 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨137, none, 1, none⟩, ⟨13, none, 1, none⟩] 4 hc139 (by decide) hok139

def hc137 : HCert := HCert.tight 3 hc138
theorem hok137 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc137 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 hc138 (by decide) hok138

def hc144 : HCert := HCert.tight 4 hc145
theorem hok144 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨139, none, 1, none⟩, ⟨13, none, 1, none⟩] hc144 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨139, none, 1, none⟩, ⟨13, none, 1, none⟩] 4 hc145 (by decide) hok145

def hc143 : HCert := HCert.tight 3 hc144
theorem hok143 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc143 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 hc144 (by decide) hok144

def hc150 : HCert := HCert.tight 4 hc151
theorem hok150 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨148, (some 148), 1, none⟩, ⟨149, none, 1, none⟩, ⟨13, none, 1, none⟩] hc150 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨148, (some 148), 1, none⟩, ⟨149, none, 1, none⟩, ⟨13, none, 1, none⟩] 4 hc151 (by decide) hok151

def hc149 : HCert := HCert.tight 3 hc150
theorem hok149 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨148, (some 148), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc149 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨148, (some 148), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 hc150 (by decide) hok150

def hc156 : HCert := HCert.tight 4 hc157
theorem hok156 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨151, none, 1, none⟩, ⟨13, none, 1, none⟩] hc156 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨151, none, 1, none⟩, ⟨13, none, 1, none⟩] 4 hc157 (by decide) hok157

def hc155 : HCert := HCert.tight 3 hc156
theorem hok155 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc155 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 hc156 (by decide) hok156

def hc162 : HCert := HCert.tight 4 hc163
theorem hok162 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨156, (some 156), 1, none⟩, ⟨157, none, 1, none⟩, ⟨13, none, 1, none⟩] hc162 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨156, (some 156), 1, none⟩, ⟨157, none, 1, none⟩, ⟨13, none, 1, none⟩] 4 hc163 (by decide) hok163

def hc161 : HCert := HCert.tight 3 hc162
theorem hok161 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨156, (some 156), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc161 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨156, (some 156), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 hc162 (by decide) hok162

def hc168 : HCert := HCert.tight 4 hc169
theorem hok168 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨163, none, 1, none⟩, ⟨13, none, 1, none⟩] hc168 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨163, none, 1, none⟩, ⟨13, none, 1, none⟩] 4 hc169 (by decide) hok169

def hc167 : HCert := HCert.tight 3 hc168
theorem hok167 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc167 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 hc168 (by decide) hok168

def hc174 : HCert := HCert.tight 4 hc175
theorem hok174 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨167, none, 1, none⟩, ⟨13, none, 1, none⟩] hc174 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨167, none, 1, none⟩, ⟨13, none, 1, none⟩] 4 hc175 (by decide) hok175

def hc173 : HCert := HCert.tight 3 hc174
theorem hok173 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc173 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 hc174 (by decide) hok174

def hc180 : HCert := HCert.tight 4 hc181
theorem hok180 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨173, none, 1, none⟩, ⟨13, none, 1, none⟩] hc180 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨173, none, 1, none⟩, ⟨13, none, 1, none⟩] 4 hc181 (by decide) hok181

def hc179 : HCert := HCert.tight 3 hc180
theorem hok179 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc179 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 hc180 (by decide) hok180

def hc186 : HCert := HCert.tight 4 hc187
theorem hok186 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨178, (some 178), 1, none⟩, ⟨179, none, 1, none⟩, ⟨13, none, 1, none⟩] hc186 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨178, (some 178), 1, none⟩, ⟨179, none, 1, none⟩, ⟨13, none, 1, none⟩] 4 hc187 (by decide) hok187

def hc185 : HCert := HCert.tight 3 hc186
theorem hok185 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨178, (some 178), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc185 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨178, (some 178), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 hc186 (by decide) hok186

def hc192 : HCert := HCert.tight 4 hc193
theorem hok192 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨180, (some 180), 1, none⟩, ⟨181, none, 1, none⟩, ⟨13, none, 1, none⟩] hc192 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨180, (some 180), 1, none⟩, ⟨181, none, 1, none⟩, ⟨13, none, 1, none⟩] 4 hc193 (by decide) hok193

def hc191 : HCert := HCert.tight 3 hc192
theorem hok191 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨180, (some 180), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc191 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨180, (some 180), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 hc192 (by decide) hok192

def hc297 : HCert := HCert.splitP 5 14641 hc298 hc299
theorem hok297 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨210, (some 210), 8, none⟩, ⟨7320, none, 1, none⟩] hc297 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨210, (some 210), 8, none⟩, ⟨7320, none, 1, none⟩] 5 14641 hc298 hc299 (by decide) hok298 hok299

def hc295 : HCert := HCert.splitP 5 7319 hc296 hc297
theorem hok295 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨210, (some 210), 8, none⟩, ⟨7318, none, 1, none⟩] hc295 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨210, (some 210), 8, none⟩, ⟨7318, none, 1, none⟩] 5 7319 hc296 hc297 (by decide) hok296 hok297

def hc293 : HCert := HCert.splitP 5 7317 hc294 hc295
theorem hok293 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨210, (some 210), 8, none⟩, ⟨3658, none, 1, none⟩] hc293 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨210, (some 210), 8, none⟩, ⟨3658, none, 1, none⟩] 5 7317 hc294 hc295 (by decide) hok294 hok295

def hc291 : HCert := HCert.splitP 5 3657 hc292 hc293
theorem hok291 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨210, (some 210), 8, none⟩, ⟨3646, none, 1, none⟩] hc291 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨210, (some 210), 8, none⟩, ⟨3646, none, 1, none⟩] 5 3657 hc292 hc293 (by decide) hok292 hok293

def hc289 : HCert := HCert.splitP 5 3645 hc290 hc291
theorem hok289 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨210, (some 210), 8, none⟩, ⟨1822, none, 1, none⟩] hc289 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨210, (some 210), 8, none⟩, ⟨1822, none, 1, none⟩] 5 3645 hc290 hc291 (by decide) hok290 hok291

def hc287 : HCert := HCert.splitP 5 1821 hc288 hc289
theorem hok287 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨210, (some 210), 8, none⟩, ⟨1814, none, 1, none⟩] hc287 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨210, (some 210), 8, none⟩, ⟨1814, none, 1, none⟩] 5 1821 hc288 hc289 (by decide) hok288 hok289

def hc285 : HCert := HCert.splitP 5 1813 hc286 hc287
theorem hok285 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨210, (some 210), 8, none⟩, ⟨906, none, 1, none⟩] hc285 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨210, (some 210), 8, none⟩, ⟨906, none, 1, none⟩] 5 1813 hc286 hc287 (by decide) hok286 hok287

def hc283 : HCert := HCert.splitP 5 905 hc284 hc285
theorem hok283 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨210, (some 210), 8, none⟩, ⟨898, none, 1, none⟩] hc283 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨210, (some 210), 8, none⟩, ⟨898, none, 1, none⟩] 5 905 hc284 hc285 (by decide) hok284 hok285

def hc281 : HCert := HCert.splitP 5 897 hc282 hc283
theorem hok281 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨210, (some 210), 8, none⟩, ⟨448, none, 1, none⟩] hc281 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨210, (some 210), 8, none⟩, ⟨448, none, 1, none⟩] 5 897 hc282 hc283 (by decide) hok282 hok283

def hc279 : HCert := HCert.splitP 5 447 hc280 hc281
theorem hok279 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨210, (some 210), 8, none⟩, ⟨446, none, 1, none⟩] hc279 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨210, (some 210), 8, none⟩, ⟨446, none, 1, none⟩] 5 447 hc280 hc281 (by decide) hok280 hok281

def hc277 : HCert := HCert.splitP 5 445 hc278 hc279
theorem hok277 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨210, (some 210), 8, none⟩, ⟨222, none, 1, none⟩] hc277 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨210, (some 210), 8, none⟩, ⟨222, none, 1, none⟩] 5 445 hc278 hc279 (by decide) hok278 hok279

def hc275 : HCert := HCert.splitE 4 7 hc276 hc277
theorem hok275 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨210, (some 210), 7, none⟩, ⟨222, none, 1, none⟩] hc275 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨210, (some 210), 7, none⟩, ⟨222, none, 1, none⟩] 4 7 hc276 hc277 (by decide) hok276 hok277

def hc273 : HCert := HCert.splitE 4 6 hc274 hc275
theorem hok273 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨210, (some 210), 6, none⟩, ⟨222, none, 1, none⟩] hc273 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨210, (some 210), 6, none⟩, ⟨222, none, 1, none⟩] 4 6 hc274 hc275 (by decide) hok274 hok275

def hc271 : HCert := HCert.splitE 4 5 hc272 hc273
theorem hok271 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨210, (some 210), 5, none⟩, ⟨222, none, 1, none⟩] hc271 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨210, (some 210), 5, none⟩, ⟨222, none, 1, none⟩] 4 5 hc272 hc273 (by decide) hok272 hok273

def hc269 : HCert := HCert.splitE 4 4 hc270 hc271
theorem hok269 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨210, (some 210), 4, none⟩, ⟨222, none, 1, none⟩] hc269 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨210, (some 210), 4, none⟩, ⟨222, none, 1, none⟩] 4 4 hc270 hc271 (by decide) hok270 hok271

def hc267 : HCert := HCert.splitE 4 3 hc268 hc269
theorem hok267 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨210, (some 210), 3, none⟩, ⟨222, none, 1, none⟩] hc267 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨210, (some 210), 3, none⟩, ⟨222, none, 1, none⟩] 4 3 hc268 hc269 (by decide) hok268 hok269

def hc265 : HCert := HCert.splitE 4 2 hc266 hc267
theorem hok265 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨210, (some 210), 2, none⟩, ⟨222, none, 1, none⟩] hc265 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨210, (some 210), 2, none⟩, ⟨222, none, 1, none⟩] 4 2 hc266 hc267 (by decide) hok266 hok267

def hc263 : HCert := HCert.splitE 4 1 hc264 hc265
theorem hok263 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨210, (some 210), 1, none⟩, ⟨222, none, 1, none⟩] hc263 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨210, (some 210), 1, none⟩, ⟨222, none, 1, none⟩] 4 1 hc264 hc265 (by decide) hok264 hok265

def hc261 : HCert := HCert.splitP 5 221 hc262 hc263
theorem hok261 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨210, (some 210), 1, none⟩, ⟨211, none, 1, none⟩] hc261 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨210, (some 210), 1, none⟩, ⟨211, none, 1, none⟩] 5 221 hc262 hc263 (by decide) hok262 hok263

def hc260 : HCert := HCert.tight 4 hc261
theorem hok260 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨210, (some 210), 1, none⟩, ⟨203, none, 1, none⟩] hc260 = true :=
  @tight_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨210, (some 210), 1, none⟩, ⟨203, none, 1, none⟩] 4 hc261 (by decide) hok261

def hc258 : HCert := HCert.splitP 4 209 hc259 hc260
theorem hok258 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨202, (some 210), 1, none⟩, ⟨203, none, 1, none⟩] hc258 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨202, (some 210), 1, none⟩, ⟨203, none, 1, none⟩] 4 209 hc259 hc260 (by decide) hok259 hok260

def hc257 : HCert := HCert.tight 4 hc258
theorem hok257 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨202, (some 210), 1, none⟩, ⟨196, none, 1, none⟩] hc257 = true :=
  @tight_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨202, (some 210), 1, none⟩, ⟨196, none, 1, none⟩] 4 hc258 (by decide) hok258

def hc255 : HCert := HCert.splitP 4 201 hc256 hc257
theorem hok255 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 210), 1, none⟩, ⟨196, none, 1, none⟩] hc255 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 210), 1, none⟩, ⟨196, none, 1, none⟩] 4 201 hc256 hc257 (by decide) hok256 hok257

def hc254 : HCert := HCert.splitP 4 210 hc255 hc300
theorem hok254 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 212), 1, none⟩, ⟨196, none, 1, none⟩] hc254 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 212), 1, none⟩, ⟨196, none, 1, none⟩] 4 210 hc255 hc300 (by decide) hok255 hok300

def hc253 : HCert := HCert.splitP 4 212 hc254 hc301
theorem hok253 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 232), 1, none⟩, ⟨196, none, 1, none⟩] hc253 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 232), 1, none⟩, ⟨196, none, 1, none⟩] 4 212 hc254 hc301 (by decide) hok254 hok301

def hc252 : HCert := HCert.splitP 4 232 hc253 hc302
theorem hok252 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 237), 1, none⟩, ⟨196, none, 1, none⟩] hc252 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 237), 1, none⟩, ⟨196, none, 1, none⟩] 4 232 hc253 hc302 (by decide) hok253 hok302

def hc251 : HCert := HCert.splitP 4 237 hc252 hc303
theorem hok251 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 282), 1, none⟩, ⟨196, none, 1, none⟩] hc251 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 282), 1, none⟩, ⟨196, none, 1, none⟩] 4 237 hc252 hc303 (by decide) hok252 hok303

def hc250 : HCert := HCert.splitP 4 282 hc251 hc304
theorem hok250 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 287), 1, none⟩, ⟨196, none, 1, none⟩] hc250 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 287), 1, none⟩, ⟨196, none, 1, none⟩] 4 282 hc251 hc304 (by decide) hok251 hok304

def hc249 : HCert := HCert.splitP 4 287 hc250 hc305
theorem hok249 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 382), 1, none⟩, ⟨196, none, 1, none⟩] hc249 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 382), 1, none⟩, ⟨196, none, 1, none⟩] 4 287 hc250 hc305 (by decide) hok250 hok305

def hc248 : HCert := HCert.splitP 4 382 hc249 hc306
theorem hok248 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 385), 1, none⟩, ⟨196, none, 1, none⟩] hc248 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, (some 385), 1, none⟩, ⟨196, none, 1, none⟩] 4 382 hc249 hc306 (by decide) hok249 hok306

def hc247 : HCert := HCert.splitP 4 385 hc248 hc307
theorem hok247 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, none, 1, none⟩, ⟨196, none, 1, none⟩] hc247 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 8, none⟩, ⟨192, none, 1, none⟩, ⟨196, none, 1, none⟩] 4 385 hc248 hc307 (by decide) hok248 hok307

def hc245 : HCert := HCert.splitE 3 7 hc246 hc247
theorem hok245 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 7, none⟩, ⟨192, none, 1, none⟩, ⟨196, none, 1, none⟩] hc245 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 7, none⟩, ⟨192, none, 1, none⟩, ⟨196, none, 1, none⟩] 3 7 hc246 hc247 (by decide) hok246 hok247

def hc243 : HCert := HCert.splitE 3 6 hc244 hc245
theorem hok243 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 6, none⟩, ⟨192, none, 1, none⟩, ⟨196, none, 1, none⟩] hc243 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨190, (some 190), 6, none⟩, ⟨192, none, 1, none⟩, ⟨196, none, 1, none⟩] 3 6 hc244 hc245 (by decide) hok244 hok245

def hc241 : HCert := HCert.splitE 2 7 hc242 hc243
theorem hok241 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 7, none⟩, ⟨190, (some 190), 6, none⟩, ⟨192, none, 1, none⟩, ⟨196, none, 1, none⟩] hc241 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 7, none⟩, ⟨190, (some 190), 6, none⟩, ⟨192, none, 1, none⟩, ⟨196, none, 1, none⟩] 2 7 hc242 hc243 (by decide) hok242 hok243

def hc239 : HCert := HCert.splitE 2 6 hc240 hc241
theorem hok239 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨190, (some 190), 6, none⟩, ⟨192, none, 1, none⟩, ⟨196, none, 1, none⟩] hc239 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨190, (some 190), 6, none⟩, ⟨192, none, 1, none⟩, ⟨196, none, 1, none⟩] 2 6 hc240 hc241 (by decide) hok240 hok241

def hc237 : HCert := HCert.splitE 0 7 hc238 hc239
theorem hok237 : checkH holes [⟨2, (some 2), 7, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨190, (some 190), 6, none⟩, ⟨192, none, 1, none⟩, ⟨196, none, 1, none⟩] hc237 = true :=
  @splitE_okH holes [⟨2, (some 2), 7, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨190, (some 190), 6, none⟩, ⟨192, none, 1, none⟩, ⟨196, none, 1, none⟩] 0 7 hc238 hc239 (by decide) hok238 hok239

def hc235 : HCert := HCert.splitE 0 6 hc236 hc237
theorem hok235 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨190, (some 190), 6, none⟩, ⟨192, none, 1, none⟩, ⟨196, none, 1, none⟩] hc235 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨190, (some 190), 6, none⟩, ⟨192, none, 1, none⟩, ⟨196, none, 1, none⟩] 0 6 hc236 hc237 (by decide) hok236 hok237

def hc233 : HCert := HCert.splitE 3 5 hc234 hc235
theorem hok233 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨190, (some 190), 5, none⟩, ⟨192, none, 1, none⟩, ⟨196, none, 1, none⟩] hc233 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨190, (some 190), 5, none⟩, ⟨192, none, 1, none⟩, ⟨196, none, 1, none⟩] 3 5 hc234 hc235 (by decide) hok234 hok235

def hc231 : HCert := HCert.splitE 3 4 hc232 hc233
theorem hok231 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨190, (some 190), 4, none⟩, ⟨192, none, 1, none⟩, ⟨196, none, 1, none⟩] hc231 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨190, (some 190), 4, none⟩, ⟨192, none, 1, none⟩, ⟨196, none, 1, none⟩] 3 4 hc232 hc233 (by decide) hok232 hok233

def hc229 : HCert := HCert.splitE 2 5 hc230 hc231
theorem hok229 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 5, none⟩, ⟨190, (some 190), 4, none⟩, ⟨192, none, 1, none⟩, ⟨196, none, 1, none⟩] hc229 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 5, none⟩, ⟨190, (some 190), 4, none⟩, ⟨192, none, 1, none⟩, ⟨196, none, 1, none⟩] 2 5 hc230 hc231 (by decide) hok230 hok231

def hc227 : HCert := HCert.splitE 2 4 hc228 hc229
theorem hok227 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨190, (some 190), 4, none⟩, ⟨192, none, 1, none⟩, ⟨196, none, 1, none⟩] hc227 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨190, (some 190), 4, none⟩, ⟨192, none, 1, none⟩, ⟨196, none, 1, none⟩] 2 4 hc228 hc229 (by decide) hok228 hok229

def hc225 : HCert := HCert.splitE 0 5 hc226 hc227
theorem hok225 : checkH holes [⟨2, (some 2), 5, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨190, (some 190), 4, none⟩, ⟨192, none, 1, none⟩, ⟨196, none, 1, none⟩] hc225 = true :=
  @splitE_okH holes [⟨2, (some 2), 5, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨190, (some 190), 4, none⟩, ⟨192, none, 1, none⟩, ⟨196, none, 1, none⟩] 0 5 hc226 hc227 (by decide) hok226 hok227

def hc223 : HCert := HCert.splitE 0 4 hc224 hc225
theorem hok223 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨190, (some 190), 4, none⟩, ⟨192, none, 1, none⟩, ⟨196, none, 1, none⟩] hc223 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨190, (some 190), 4, none⟩, ⟨192, none, 1, none⟩, ⟨196, none, 1, none⟩] 0 4 hc224 hc225 (by decide) hok224 hok225

def hc221 : HCert := HCert.splitE 3 3 hc222 hc223
theorem hok221 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨190, (some 190), 3, none⟩, ⟨192, none, 1, none⟩, ⟨196, none, 1, none⟩] hc221 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨190, (some 190), 3, none⟩, ⟨192, none, 1, none⟩, ⟨196, none, 1, none⟩] 3 3 hc222 hc223 (by decide) hok222 hok223

def hc219 : HCert := HCert.splitE 3 2 hc220 hc221
theorem hok219 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨190, (some 190), 2, none⟩, ⟨192, none, 1, none⟩, ⟨196, none, 1, none⟩] hc219 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨190, (some 190), 2, none⟩, ⟨192, none, 1, none⟩, ⟨196, none, 1, none⟩] 3 2 hc220 hc221 (by decide) hok220 hok221

def hc217 : HCert := HCert.splitE 2 3 hc218 hc219
theorem hok217 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 3, none⟩, ⟨190, (some 190), 2, none⟩, ⟨192, none, 1, none⟩, ⟨196, none, 1, none⟩] hc217 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 3, none⟩, ⟨190, (some 190), 2, none⟩, ⟨192, none, 1, none⟩, ⟨196, none, 1, none⟩] 2 3 hc218 hc219 (by decide) hok218 hok219

def hc215 : HCert := HCert.splitE 2 2 hc216 hc217
theorem hok215 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨190, (some 190), 2, none⟩, ⟨192, none, 1, none⟩, ⟨196, none, 1, none⟩] hc215 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨190, (some 190), 2, none⟩, ⟨192, none, 1, none⟩, ⟨196, none, 1, none⟩] 2 2 hc216 hc217 (by decide) hok216 hok217

def hc213 : HCert := HCert.splitE 0 3 hc214 hc215
theorem hok213 : checkH holes [⟨2, (some 2), 3, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨190, (some 190), 2, none⟩, ⟨192, none, 1, none⟩, ⟨196, none, 1, none⟩] hc213 = true :=
  @splitE_okH holes [⟨2, (some 2), 3, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨190, (some 190), 2, none⟩, ⟨192, none, 1, none⟩, ⟨196, none, 1, none⟩] 0 3 hc214 hc215 (by decide) hok214 hok215

def hc211 : HCert := HCert.splitE 0 2 hc212 hc213
theorem hok211 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨190, (some 190), 2, none⟩, ⟨192, none, 1, none⟩, ⟨196, none, 1, none⟩] hc211 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨190, (some 190), 2, none⟩, ⟨192, none, 1, none⟩, ⟨196, none, 1, none⟩] 0 2 hc212 hc213 (by decide) hok212 hok213

def hc210 : HCert := HCert.splitE 1 1 hc211 hc308
theorem hok210 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 2, none⟩, ⟨190, (some 190), 2, none⟩, ⟨192, none, 1, none⟩, ⟨196, none, 1, none⟩] hc210 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 2, none⟩, ⟨190, (some 190), 2, none⟩, ⟨192, none, 1, none⟩, ⟨196, none, 1, none⟩] 1 1 hc211 hc308 (by decide) hok211 hok308

def hc208 : HCert := HCert.splitE 3 1 hc209 hc210
theorem hok208 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 2, none⟩, ⟨190, (some 190), 1, none⟩, ⟨192, none, 1, none⟩, ⟨196, none, 1, none⟩] hc208 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 2, none⟩, ⟨190, (some 190), 1, none⟩, ⟨192, none, 1, none⟩, ⟨196, none, 1, none⟩] 3 1 hc209 hc210 (by decide) hok209 hok210

def hc206 : HCert := HCert.splitE 2 1 hc207 hc208
theorem hok206 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨192, none, 1, none⟩, ⟨196, none, 1, none⟩] hc206 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨192, none, 1, none⟩, ⟨196, none, 1, none⟩] 2 1 hc207 hc208 (by decide) hok207 hok208

def hc204 : HCert := HCert.splitE 0 1 hc205 hc206
theorem hok204 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨192, none, 1, none⟩, ⟨196, none, 1, none⟩] hc204 = true :=
  @splitE_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨192, none, 1, none⟩, ⟨196, none, 1, none⟩] 0 1 hc205 hc206 (by decide) hok205 hok206

def hc202 : HCert := HCert.splitP 5 195 hc203 hc204
theorem hok202 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨192, none, 1, none⟩, ⟨193, none, 1, none⟩] hc202 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨192, none, 1, none⟩, ⟨193, none, 1, none⟩] 5 195 hc203 hc204 (by decide) hok203 hok204

def hc201 : HCert := HCert.tight 4 hc202
theorem hok201 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨192, none, 1, none⟩, ⟨192, none, 1, none⟩] hc201 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨192, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 hc202 (by decide) hok202

def hc199 : HCert := HCert.splitP 4 191 hc200 hc201
theorem hok199 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨191, none, 1, none⟩, ⟨192, none, 1, none⟩] hc199 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨191, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 191 hc200 hc201 (by decide) hok200 hok201

def hc198 : HCert := HCert.tight 4 hc199
theorem hok198 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨191, none, 1, none⟩, ⟨13, none, 1, none⟩] hc198 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨191, none, 1, none⟩, ⟨13, none, 1, none⟩] 4 hc199 (by decide) hok199

def hc197 : HCert := HCert.tight 3 hc198
theorem hok197 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc197 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 hc198 (by decide) hok198

def hc350 : HCert := HCert.splitE 0 6 hc351 hc352
theorem hok350 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨192, (some 192), 6, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] hc350 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨192, (some 192), 6, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] 0 6 hc351 hc352 (by decide) hok351 hok352

def hc348 : HCert := HCert.splitE 3 5 hc349 hc350
theorem hok348 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨192, (some 192), 5, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] hc348 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨192, (some 192), 5, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] 3 5 hc349 hc350 (by decide) hok349 hok350

def hc346 : HCert := HCert.splitE 3 4 hc347 hc348
theorem hok346 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨192, (some 192), 4, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] hc346 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨192, (some 192), 4, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] 3 4 hc347 hc348 (by decide) hok347 hok348

def hc344 : HCert := HCert.splitE 2 5 hc345 hc346
theorem hok344 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 5, none⟩, ⟨192, (some 192), 4, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] hc344 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 5, none⟩, ⟨192, (some 192), 4, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] 2 5 hc345 hc346 (by decide) hok345 hok346

def hc342 : HCert := HCert.splitE 2 4 hc343 hc344
theorem hok342 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨192, (some 192), 4, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] hc342 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨192, (some 192), 4, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] 2 4 hc343 hc344 (by decide) hok343 hok344

def hc340 : HCert := HCert.splitE 0 5 hc341 hc342
theorem hok340 : checkH holes [⟨2, (some 2), 5, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨192, (some 192), 4, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] hc340 = true :=
  @splitE_okH holes [⟨2, (some 2), 5, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨192, (some 192), 4, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] 0 5 hc341 hc342 (by decide) hok341 hok342

def hc338 : HCert := HCert.splitE 0 4 hc339 hc340
theorem hok338 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨192, (some 192), 4, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] hc338 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨192, (some 192), 4, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] 0 4 hc339 hc340 (by decide) hok339 hok340

def hc336 : HCert := HCert.splitE 3 3 hc337 hc338
theorem hok336 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨192, (some 192), 3, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] hc336 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨192, (some 192), 3, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] 3 3 hc337 hc338 (by decide) hok337 hok338

def hc334 : HCert := HCert.splitE 3 2 hc335 hc336
theorem hok334 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨192, (some 192), 2, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] hc334 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨192, (some 192), 2, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] 3 2 hc335 hc336 (by decide) hok335 hok336

def hc332 : HCert := HCert.splitE 2 3 hc333 hc334
theorem hok332 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 3, none⟩, ⟨192, (some 192), 2, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] hc332 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 3, none⟩, ⟨192, (some 192), 2, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] 2 3 hc333 hc334 (by decide) hok333 hok334

def hc330 : HCert := HCert.splitE 2 2 hc331 hc332
theorem hok330 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨192, (some 192), 2, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] hc330 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨192, (some 192), 2, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] 2 2 hc331 hc332 (by decide) hok331 hok332

def hc328 : HCert := HCert.splitE 0 3 hc329 hc330
theorem hok328 : checkH holes [⟨2, (some 2), 3, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨192, (some 192), 2, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] hc328 = true :=
  @splitE_okH holes [⟨2, (some 2), 3, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨192, (some 192), 2, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] 0 3 hc329 hc330 (by decide) hok329 hok330

def hc326 : HCert := HCert.splitE 0 2 hc327 hc328
theorem hok326 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨192, (some 192), 2, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] hc326 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨192, (some 192), 2, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] 0 2 hc327 hc328 (by decide) hok327 hok328

def hc324 : HCert := HCert.splitE 3 1 hc325 hc326
theorem hok324 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨192, (some 192), 1, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] hc324 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨192, (some 192), 1, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] 3 1 hc325 hc326 (by decide) hok325 hok326

def hc323 : HCert := HCert.splitE 1 1 hc324 hc353
theorem hok323 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 2, none⟩, ⟨192, (some 192), 1, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] hc323 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 2, none⟩, ⟨192, (some 192), 1, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] 1 1 hc324 hc353 (by decide) hok324 hok353

def hc321 : HCert := HCert.splitE 2 1 hc322 hc323
theorem hok321 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨192, (some 192), 1, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] hc321 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨192, (some 192), 1, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] 2 1 hc322 hc323 (by decide) hok322 hok323

def hc319 : HCert := HCert.splitE 0 1 hc320 hc321
theorem hok319 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨192, (some 192), 1, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] hc319 = true :=
  @splitE_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨192, (some 192), 1, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] 0 1 hc320 hc321 (by decide) hok320 hok321

def hc317 : HCert := HCert.splitP 5 197 hc318 hc319
theorem hok317 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨192, (some 192), 1, none⟩, ⟨196, none, 1, none⟩, ⟨197, none, 1, none⟩] hc317 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨192, (some 192), 1, none⟩, ⟨196, none, 1, none⟩, ⟨197, none, 1, none⟩] 5 197 hc318 hc319 (by decide) hok318 hok319

def hc316 : HCert := HCert.tight 4 hc317
theorem hok316 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨192, (some 192), 1, none⟩, ⟨196, none, 1, none⟩, ⟨194, none, 1, none⟩] hc316 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨192, (some 192), 1, none⟩, ⟨196, none, 1, none⟩, ⟨194, none, 1, none⟩] 4 hc317 (by decide) hok317

def hc314 : HCert := HCert.splitP 4 195 hc315 hc316
theorem hok314 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨192, (some 192), 1, none⟩, ⟨193, none, 1, none⟩, ⟨194, none, 1, none⟩] hc314 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨192, (some 192), 1, none⟩, ⟨193, none, 1, none⟩, ⟨194, none, 1, none⟩] 4 195 hc315 hc316 (by decide) hok315 hok316

def hc313 : HCert := HCert.tight 4 hc314
theorem hok313 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨192, (some 192), 1, none⟩, ⟨193, none, 1, none⟩, ⟨13, none, 1, none⟩] hc313 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨192, (some 192), 1, none⟩, ⟨193, none, 1, none⟩, ⟨13, none, 1, none⟩] 4 hc314 (by decide) hok314

def hc312 : HCert := HCert.tight 3 hc313
theorem hok312 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨192, (some 192), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc312 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨192, (some 192), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 hc313 (by decide) hok313

def hc358 : HCert := HCert.tight 4 hc359
theorem hok358 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨196, (some 196), 1, none⟩, ⟨197, none, 1, none⟩, ⟨13, none, 1, none⟩] hc358 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨196, (some 196), 1, none⟩, ⟨197, none, 1, none⟩, ⟨13, none, 1, none⟩] 4 hc359 (by decide) hok359

def hc357 : HCert := HCert.tight 3 hc358
theorem hok357 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨196, (some 196), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc357 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨196, (some 196), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 hc358 (by decide) hok358

def hc414 : HCert := HCert.splitP 3 221 hc415 hc416
theorem hok414 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨210, (some 232), 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc414 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨210, (some 232), 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] 3 221 hc415 hc416 (by decide) hok415 hok416

def hc413 : HCert := HCert.splitP 3 232 hc414 hc417
theorem hok413 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨210, (some 233), 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc413 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨210, (some 233), 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] 3 232 hc414 hc417 (by decide) hok414 hok417

def hc412 : HCert := HCert.splitP 3 233 hc413 hc418
theorem hok412 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨210, (some 256), 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc412 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨210, (some 256), 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] 3 233 hc413 hc418 (by decide) hok413 hok418

def hc411 : HCert := HCert.splitP 3 256 hc412 hc419
theorem hok411 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨210, (some 261), 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc411 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨210, (some 261), 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] 3 256 hc412 hc419 (by decide) hok412 hok419

def hc410 : HCert := HCert.splitP 3 261 hc411 hc420
theorem hok410 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨210, (some 312), 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc410 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨210, (some 312), 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] 3 261 hc411 hc420 (by decide) hok411 hok420

def hc409 : HCert := HCert.splitP 3 312 hc410 hc421
theorem hok409 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨210, (some 315), 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc409 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨210, (some 315), 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] 3 312 hc410 hc421 (by decide) hok410 hok421

def hc408 : HCert := HCert.splitP 3 315 hc409 hc422
theorem hok408 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨210, (some 420), 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc408 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨210, (some 420), 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] 3 315 hc409 hc422 (by decide) hok409 hok422

def hc407 : HCert := HCert.splitP 3 420 hc408 hc423
theorem hok407 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨210, (some 421), 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc407 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨210, (some 421), 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] 3 420 hc408 hc423 (by decide) hok408 hok423

def hc406 : HCert := HCert.splitP 3 421 hc407 hc424
theorem hok406 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc406 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] 3 421 hc407 hc424 (by decide) hok407 hok424

def hc404 : HCert := HCert.splitE 2 7 hc405 hc406
theorem hok404 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 7, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc404 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 7, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] 2 7 hc405 hc406 (by decide) hok405 hok406

def hc402 : HCert := HCert.splitE 2 6 hc403 hc404
theorem hok402 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc402 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] 2 6 hc403 hc404 (by decide) hok403 hok404

def hc400 : HCert := HCert.splitE 0 7 hc401 hc402
theorem hok400 : checkH holes [⟨2, (some 2), 7, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc400 = true :=
  @splitE_okH holes [⟨2, (some 2), 7, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] 0 7 hc401 hc402 (by decide) hok401 hok402

def hc398 : HCert := HCert.splitE 0 6 hc399 hc400
theorem hok398 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc398 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] 0 6 hc399 hc400 (by decide) hok399 hok400

def hc396 : HCert := HCert.splitE 2 5 hc397 hc398
theorem hok396 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 5, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc396 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 5, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] 2 5 hc397 hc398 (by decide) hok397 hok398

def hc394 : HCert := HCert.splitE 2 4 hc395 hc396
theorem hok394 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc394 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] 2 4 hc395 hc396 (by decide) hok395 hok396

def hc392 : HCert := HCert.splitE 0 5 hc393 hc394
theorem hok392 : checkH holes [⟨2, (some 2), 5, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc392 = true :=
  @splitE_okH holes [⟨2, (some 2), 5, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] 0 5 hc393 hc394 (by decide) hok393 hok394

def hc390 : HCert := HCert.splitE 0 4 hc391 hc392
theorem hok390 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc390 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] 0 4 hc391 hc392 (by decide) hok391 hok392

def hc388 : HCert := HCert.splitE 2 3 hc389 hc390
theorem hok388 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 3, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc388 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 3, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] 2 3 hc389 hc390 (by decide) hok389 hok390

def hc386 : HCert := HCert.splitE 2 2 hc387 hc388
theorem hok386 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc386 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] 2 2 hc387 hc388 (by decide) hok387 hok388

def hc384 : HCert := HCert.splitE 0 3 hc385 hc386
theorem hok384 : checkH holes [⟨2, (some 2), 3, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc384 = true :=
  @splitE_okH holes [⟨2, (some 2), 3, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] 0 3 hc385 hc386 (by decide) hok385 hok386

def hc382 : HCert := HCert.splitE 0 2 hc383 hc384
theorem hok382 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc382 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] 0 2 hc383 hc384 (by decide) hok383 hok384

def hc381 : HCert := HCert.splitE 1 1 hc382 hc425
theorem hok381 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 2, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc381 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 2, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] 1 1 hc382 hc425 (by decide) hok382 hok425

def hc379 : HCert := HCert.splitE 2 1 hc380 hc381
theorem hok379 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc379 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] 2 1 hc380 hc381 (by decide) hok380 hok381

def hc377 : HCert := HCert.splitE 0 1 hc378 hc379
theorem hok377 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc377 = true :=
  @splitE_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] 0 1 hc378 hc379 (by decide) hok378 hok379

def hc375 : HCert := HCert.splitP 5 225 hc376 hc377
theorem hok375 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨223, none, 1, none⟩] hc375 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨223, none, 1, none⟩] 5 225 hc376 hc377 (by decide) hok376 hok377

def hc374 : HCert := HCert.tight 4 hc375
theorem hok374 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨212, none, 1, none⟩] hc374 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨212, none, 1, none⟩] 4 hc375 (by decide) hok375

def hc372 : HCert := HCert.splitP 4 221 hc373 hc374
theorem hok372 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨210, none, 1, none⟩, ⟨211, none, 1, none⟩, ⟨212, none, 1, none⟩] hc372 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨210, none, 1, none⟩, ⟨211, none, 1, none⟩, ⟨212, none, 1, none⟩] 4 221 hc373 hc374 (by decide) hok373 hok374

def hc371 : HCert := HCert.tight 4 hc372
theorem hok371 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨210, none, 1, none⟩, ⟨211, none, 1, none⟩, ⟨202, none, 1, none⟩] hc371 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨210, none, 1, none⟩, ⟨211, none, 1, none⟩, ⟨202, none, 1, none⟩] 4 hc372 (by decide) hok372

def hc370 : HCert := HCert.tight 3 hc371
theorem hok370 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨210, none, 1, none⟩, ⟨201, none, 1, none⟩, ⟨202, none, 1, none⟩] hc370 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨210, none, 1, none⟩, ⟨201, none, 1, none⟩, ⟨202, none, 1, none⟩] 3 hc371 (by decide) hok371

def hc368 : HCert := HCert.splitP 3 209 hc369 hc370
theorem hok368 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨200, none, 1, none⟩, ⟨201, none, 1, none⟩, ⟨202, none, 1, none⟩] hc368 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨200, none, 1, none⟩, ⟨201, none, 1, none⟩, ⟨202, none, 1, none⟩] 3 209 hc369 hc370 (by decide) hok369 hok370

def hc367 : HCert := HCert.tight 4 hc368
theorem hok367 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨200, none, 1, none⟩, ⟨201, none, 1, none⟩, ⟨13, none, 1, none⟩] hc367 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨200, none, 1, none⟩, ⟨201, none, 1, none⟩, ⟨13, none, 1, none⟩] 4 hc368 (by decide) hok368

def hc366 : HCert := HCert.tight 3 hc367
theorem hok366 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨200, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc366 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨200, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 hc367 (by decide) hok367

def hc364 : HCert := HCert.splitP 3 199 hc365 hc366
theorem hok364 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨199, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc364 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨199, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 199 hc365 hc366 (by decide) hok365 hok366

def hc362 : HCert := HCert.splitP 3 198 hc363 hc364
theorem hok362 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨198, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc362 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨198, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 198 hc363 hc364 (by decide) hok363 hok364

def hc360 : HCert := HCert.splitP 3 197 hc361 hc362
theorem hok360 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨197, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc360 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨197, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 197 hc361 hc362 (by decide) hok361 hok362

def hc356 : HCert := HCert.splitP 3 196 hc357 hc360
theorem hok356 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨196, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc356 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨196, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 196 hc357 hc360 (by decide) hok357 hok360

def hc354 : HCert := HCert.splitP 3 195 hc355 hc356
theorem hok354 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨193, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc354 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨193, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 195 hc355 hc356 (by decide) hok355 hok356

def hc311 : HCert := HCert.splitP 3 192 hc312 hc354
theorem hok311 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨192, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc311 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨192, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 192 hc312 hc354 (by decide) hok312 hok354

def hc309 : HCert := HCert.splitP 3 191 hc310 hc311
theorem hok309 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨191, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc309 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨191, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 191 hc310 hc311 (by decide) hok310 hok311

def hc196 : HCert := HCert.splitP 3 190 hc197 hc309
theorem hok196 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨190, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc196 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨190, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 190 hc197 hc309 (by decide) hok197 hok309

def hc194 : HCert := HCert.splitP 3 189 hc195 hc196
theorem hok194 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨181, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc194 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨181, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 189 hc195 hc196 (by decide) hok195 hok196

def hc190 : HCert := HCert.splitP 3 180 hc191 hc194
theorem hok190 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨180, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc190 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨180, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 180 hc191 hc194 (by decide) hok191 hok194

def hc188 : HCert := HCert.splitP 3 179 hc189 hc190
theorem hok188 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨179, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc188 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨179, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 179 hc189 hc190 (by decide) hok189 hok190

def hc184 : HCert := HCert.splitP 3 178 hc185 hc188
theorem hok184 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨178, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc184 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨178, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 178 hc185 hc188 (by decide) hok185 hok188

def hc182 : HCert := HCert.splitP 3 177 hc183 hc184
theorem hok182 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨173, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc182 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨173, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 177 hc183 hc184 (by decide) hok183 hok184

def hc178 : HCert := HCert.splitP 3 172 hc179 hc182
theorem hok178 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc178 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 172 hc179 hc182 (by decide) hok179 hok182

def hc176 : HCert := HCert.splitP 3 171 hc177 hc178
theorem hok176 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨167, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc176 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨167, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 171 hc177 hc178 (by decide) hok177 hok178

def hc172 : HCert := HCert.splitP 3 166 hc173 hc176
theorem hok172 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc172 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 166 hc173 hc176 (by decide) hok173 hok176

def hc170 : HCert := HCert.splitP 3 165 hc171 hc172
theorem hok170 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨163, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc170 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨163, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 165 hc171 hc172 (by decide) hok171 hok172

def hc166 : HCert := HCert.splitP 3 162 hc167 hc170
theorem hok166 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc166 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨162, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 162 hc167 hc170 (by decide) hok167 hok170

def hc164 : HCert := HCert.splitP 3 161 hc165 hc166
theorem hok164 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨157, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc164 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨157, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 161 hc165 hc166 (by decide) hok165 hok166

def hc160 : HCert := HCert.splitP 3 156 hc161 hc164
theorem hok160 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨156, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc160 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨156, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 156 hc161 hc164 (by decide) hok161 hok164

def hc158 : HCert := HCert.splitP 3 155 hc159 hc160
theorem hok158 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨151, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc158 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨151, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 155 hc159 hc160 (by decide) hok159 hok160

def hc154 : HCert := HCert.splitP 3 150 hc155 hc158
theorem hok154 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc154 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨150, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 150 hc155 hc158 (by decide) hok155 hok158

def hc152 : HCert := HCert.splitP 3 149 hc153 hc154
theorem hok152 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨149, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc152 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨149, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 149 hc153 hc154 (by decide) hok153 hok154

def hc148 : HCert := HCert.splitP 3 148 hc149 hc152
theorem hok148 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨148, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc148 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨148, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 148 hc149 hc152 (by decide) hok149 hok152

def hc146 : HCert := HCert.splitP 3 147 hc147 hc148
theorem hok146 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨139, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc146 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨139, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 147 hc147 hc148 (by decide) hok147 hok148

def hc142 : HCert := HCert.splitP 3 138 hc143 hc146
theorem hok142 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc142 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨138, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 138 hc143 hc146 (by decide) hok143 hok146

def hc140 : HCert := HCert.splitP 3 137 hc141 hc142
theorem hok140 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨137, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc140 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨137, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 137 hc141 hc142 (by decide) hok141 hok142

def hc136 : HCert := HCert.splitP 3 136 hc137 hc140
theorem hok136 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc136 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 136 hc137 hc140 (by decide) hok137 hok140

def hc134 : HCert := HCert.splitP 3 135 hc135 hc136
theorem hok134 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨131, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc134 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨131, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 135 hc135 hc136 (by decide) hok135 hok136

def hc130 : HCert := HCert.splitP 3 130 hc131 hc134
theorem hok130 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨130, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc130 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨130, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 130 hc131 hc134 (by decide) hok131 hok134

def hc128 : HCert := HCert.splitP 3 129 hc129 hc130
theorem hok128 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨127, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc128 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨127, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 129 hc129 hc130 (by decide) hok129 hok130

def hc124 : HCert := HCert.splitP 3 126 hc125 hc128
theorem hok124 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨126, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc124 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨126, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 126 hc125 hc128 (by decide) hok125 hok128

def hc122 : HCert := HCert.splitP 3 125 hc123 hc124
theorem hok122 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨113, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc122 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨113, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 125 hc123 hc124 (by decide) hok123 hok124

def hc118 : HCert := HCert.splitP 3 112 hc119 hc122
theorem hok118 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨112, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc118 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨112, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 112 hc119 hc122 (by decide) hok119 hok122

def hc116 : HCert := HCert.splitP 3 111 hc117 hc118
theorem hok116 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨109, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc116 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨109, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 111 hc117 hc118 (by decide) hok117 hok118

def hc112 : HCert := HCert.splitP 3 108 hc113 hc116
theorem hok112 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨108, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc112 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨108, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 108 hc113 hc116 (by decide) hok113 hok116

def hc110 : HCert := HCert.splitP 3 107 hc111 hc112
theorem hok110 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨107, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc110 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨107, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 107 hc111 hc112 (by decide) hok111 hok112

def hc106 : HCert := HCert.splitP 3 106 hc107 hc110
theorem hok106 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨106, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc106 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨106, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 106 hc107 hc110 (by decide) hok107 hok110

def hc104 : HCert := HCert.splitP 3 105 hc105 hc106
theorem hok104 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨103, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc104 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨103, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 105 hc105 hc106 (by decide) hok105 hok106

def hc100 : HCert := HCert.splitP 3 102 hc101 hc104
theorem hok100 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨102, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc100 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨102, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 102 hc101 hc104 (by decide) hok101 hok104

def hc98 : HCert := HCert.splitP 3 101 hc99 hc100
theorem hok98 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨101, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc98 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨101, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 101 hc99 hc100 (by decide) hok99 hok100

def hc94 : HCert := HCert.splitP 3 100 hc95 hc98
theorem hok94 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨100, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc94 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨100, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 100 hc95 hc98 (by decide) hok95 hok98

def hc92 : HCert := HCert.splitP 3 99 hc93 hc94
theorem hok92 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨97, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc92 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨97, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 99 hc93 hc94 (by decide) hok93 hok94

def hc90 : HCert := HCert.splitP 3 96 hc91 hc92
theorem hok90 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨96, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc90 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨96, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 96 hc91 hc92 (by decide) hok91 hok92

def hc88 : HCert := HCert.splitP 3 95 hc89 hc90
theorem hok88 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨89, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc88 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨89, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 95 hc89 hc90 (by decide) hok89 hok90

def hc86 : HCert := HCert.splitP 3 88 hc87 hc88
theorem hok86 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨88, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc86 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨88, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 88 hc87 hc88 (by decide) hok87 hok88

def hc84 : HCert := HCert.splitP 3 87 hc85 hc86
theorem hok84 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨83, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc84 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨83, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 87 hc85 hc86 (by decide) hok85 hok86

def hc82 : HCert := HCert.splitP 3 82 hc83 hc84
theorem hok82 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨82, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc82 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨82, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 82 hc83 hc84 (by decide) hok83 hok84

def hc80 : HCert := HCert.splitP 3 81 hc81 hc82
theorem hok80 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨79, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc80 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨79, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 81 hc81 hc82 (by decide) hok81 hok82

def hc78 : HCert := HCert.splitP 3 78 hc79 hc80
theorem hok78 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨78, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc78 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨78, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 78 hc79 hc80 (by decide) hok79 hok80

def hc76 : HCert := HCert.splitP 3 77 hc77 hc78
theorem hok76 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨73, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc76 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨73, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 77 hc77 hc78 (by decide) hok77 hok78

def hc72 : HCert := HCert.splitP 3 72 hc73 hc76
theorem hok72 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc72 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 72 hc73 hc76 (by decide) hok73 hok76

def hc70 : HCert := HCert.splitP 3 71 hc71 hc72
theorem hok70 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨71, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc70 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨71, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 71 hc71 hc72 (by decide) hok71 hok72

def hc68 : HCert := HCert.splitP 3 70 hc69 hc70
theorem hok68 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨70, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc68 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨70, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 70 hc69 hc70 (by decide) hok69 hok70

def hc66 : HCert := HCert.splitP 3 69 hc67 hc68
theorem hok66 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨67, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc66 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨67, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 69 hc67 hc68 (by decide) hok67 hok68

def hc64 : HCert := HCert.splitP 3 66 hc65 hc66
theorem hok64 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨66, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc64 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨66, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 66 hc65 hc66 (by decide) hok65 hok66

def hc62 : HCert := HCert.splitP 3 65 hc63 hc64
theorem hok62 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨61, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc62 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨61, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 65 hc63 hc64 (by decide) hok63 hok64

def hc60 : HCert := HCert.splitP 3 60 hc61 hc62
theorem hok60 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨60, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc60 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨60, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 60 hc61 hc62 (by decide) hok61 hok62

def hc58 : HCert := HCert.splitP 3 59 hc59 hc60
theorem hok58 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨59, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc58 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨59, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 59 hc59 hc60 (by decide) hok59 hok60

def hc56 : HCert := HCert.splitP 3 58 hc57 hc58
theorem hok56 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨58, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc56 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨58, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 58 hc57 hc58 (by decide) hok57 hok58

def hc54 : HCert := HCert.splitP 3 57 hc55 hc56
theorem hok54 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨53, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc54 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨53, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 57 hc55 hc56 (by decide) hok55 hok56

def hc52 : HCert := HCert.splitP 3 52 hc53 hc54
theorem hok52 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨52, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc52 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨52, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 52 hc53 hc54 (by decide) hok53 hok54

def hc50 : HCert := HCert.splitP 3 51 hc51 hc52
theorem hok50 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨47, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc50 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨47, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 51 hc51 hc52 (by decide) hok51 hok52

def hc48 : HCert := HCert.splitP 3 46 hc49 hc50
theorem hok48 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨46, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc48 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨46, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 46 hc49 hc50 (by decide) hok49 hok50

def hc46 : HCert := HCert.splitP 3 45 hc47 hc48
theorem hok46 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨43, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc46 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨43, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 45 hc47 hc48 (by decide) hok47 hok48

def hc44 : HCert := HCert.splitP 3 42 hc45 hc46
theorem hok44 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨42, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc44 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨42, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 42 hc45 hc46 (by decide) hok45 hok46

def hc42 : HCert := HCert.splitP 3 41 hc43 hc44
theorem hok42 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨41, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc42 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨41, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 41 hc43 hc44 (by decide) hok43 hok44

def hc40 : HCert := HCert.splitP 3 40 hc41 hc42
theorem hok40 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨40, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc40 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨40, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 40 hc41 hc42 (by decide) hok41 hok42

def hc38 : HCert := HCert.splitP 3 39 hc39 hc40
theorem hok38 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨37, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc38 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨37, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 39 hc39 hc40 (by decide) hok39 hok40

def hc36 : HCert := HCert.splitP 3 36 hc37 hc38
theorem hok36 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨36, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc36 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨36, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 36 hc37 hc38 (by decide) hok37 hok38

def hc34 : HCert := HCert.splitP 3 35 hc35 hc36
theorem hok34 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨31, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc34 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨31, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 35 hc35 hc36 (by decide) hok35 hok36

def hc32 : HCert := HCert.splitP 3 30 hc33 hc34
theorem hok32 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨30, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc32 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨30, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 30 hc33 hc34 (by decide) hok33 hok34

def hc30 : HCert := HCert.splitP 3 29 hc31 hc32
theorem hok30 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨29, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc30 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨29, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 29 hc31 hc32 (by decide) hok31 hok32

def hc28 : HCert := HCert.splitP 3 28 hc29 hc30
theorem hok28 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc28 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 28 hc29 hc30 (by decide) hok29 hok30

def hc26 : HCert := HCert.splitP 3 27 hc27 hc28
theorem hok26 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨23, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc26 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨23, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 27 hc27 hc28 (by decide) hok27 hok28

def hc24 : HCert := HCert.splitP 3 22 hc25 hc26
theorem hok24 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨22, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc24 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨22, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 22 hc25 hc26 (by decide) hok25 hok26

def hc22 : HCert := HCert.splitP 3 21 hc23 hc24
theorem hok22 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨19, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc22 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨19, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 21 hc23 hc24 (by decide) hok23 hok24

def hc20 : HCert := HCert.splitP 3 18 hc21 hc22
theorem hok20 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨18, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc20 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨18, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 18 hc21 hc22 (by decide) hok21 hok22

def hc18 : HCert := HCert.splitP 3 17 hc19 hc20
theorem hok18 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨17, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc18 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨17, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 17 hc19 hc20 (by decide) hok19 hok20

def hc16 : HCert := HCert.splitP 3 16 hc17 hc18
theorem hok16 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨16, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc16 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨16, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 16 hc17 hc18 (by decide) hok17 hok18

def hc14 : HCert := HCert.splitP 3 15 hc15 hc16
theorem hok14 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨13, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc14 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨13, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 15 hc15 hc16 (by decide) hok15 hok16

def hc12 : HCert := HCert.splitP 3 12 hc13 hc14
theorem hok12 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨12, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc12 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨12, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 12 hc13 hc14 (by decide) hok13 hok14

def hc10 : HCert := HCert.splitP 3 11 hc11 hc12
theorem hok10 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨11, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc10 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨11, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 11 hc11 hc12 (by decide) hok11 hok12

def hc9 : HCert := HCert.tight 4 hc10
theorem hok9 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨11, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨8, none, 1, none⟩] hc9 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨11, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨8, none, 1, none⟩] 4 hc10 (by decide) hok10

def hc8 : HCert := HCert.tight 3 hc9
theorem hok8 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨11, none, 1, none⟩, ⟨7, none, 1, none⟩, ⟨8, none, 1, none⟩] hc8 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨11, none, 1, none⟩, ⟨7, none, 1, none⟩, ⟨8, none, 1, none⟩] 3 hc9 (by decide) hok9

def hc7 : HCert := HCert.tight 2 hc8
theorem hok7 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨6, none, 1, none⟩, ⟨7, none, 1, none⟩, ⟨8, none, 1, none⟩] hc7 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨6, none, 1, none⟩, ⟨7, none, 1, none⟩, ⟨8, none, 1, none⟩] 2 hc8 (by decide) hok8

def hc460 : HCert := HCert.tight 4 hc461
theorem hok460 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨40, (some 40), 1, none⟩, ⟨41, none, 1, none⟩, ⟨15, none, 1, none⟩] hc460 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨40, (some 40), 1, none⟩, ⟨41, none, 1, none⟩, ⟨15, none, 1, none⟩] 4 hc461 (by decide) hok461

def hc459 : HCert := HCert.tight 3 hc460
theorem hok459 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨40, (some 40), 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc459 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨40, (some 40), 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] 3 hc460 (by decide) hok460

def hc466 : HCert := HCert.tight 4 hc467
theorem hok466 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨42, (some 42), 1, none⟩, ⟨43, none, 1, none⟩, ⟨15, none, 1, none⟩] hc466 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨42, (some 42), 1, none⟩, ⟨43, none, 1, none⟩, ⟨15, none, 1, none⟩] 4 hc467 (by decide) hok467

def hc465 : HCert := HCert.tight 3 hc466
theorem hok465 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨42, (some 42), 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc465 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨42, (some 42), 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] 3 hc466 (by decide) hok466

def hc472 : HCert := HCert.tight 4 hc473
theorem hok472 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨46, (some 46), 1, none⟩, ⟨47, none, 1, none⟩, ⟨15, none, 1, none⟩] hc472 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨46, (some 46), 1, none⟩, ⟨47, none, 1, none⟩, ⟨15, none, 1, none⟩] 4 hc473 (by decide) hok473

def hc471 : HCert := HCert.tight 3 hc472
theorem hok471 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨46, (some 46), 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc471 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨46, (some 46), 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] 3 hc472 (by decide) hok472

def hc478 : HCert := HCert.tight 4 hc479
theorem hok478 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨53, none, 1, none⟩, ⟨15, none, 1, none⟩] hc478 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨53, none, 1, none⟩, ⟨15, none, 1, none⟩] 4 hc479 (by decide) hok479

def hc477 : HCert := HCert.tight 3 hc478
theorem hok477 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc477 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] 3 hc478 (by decide) hok478

def hc488 : HCert := HCert.tight 4 hc489
theorem hok488 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨61, none, 1, none⟩, ⟨15, none, 1, none⟩] hc488 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨61, none, 1, none⟩, ⟨15, none, 1, none⟩] 4 hc489 (by decide) hok489

def hc487 : HCert := HCert.tight 3 hc488
theorem hok487 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc487 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] 3 hc488 (by decide) hok488

def hc498 : HCert := HCert.tight 4 hc499
theorem hok498 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨70, (some 70), 1, none⟩, ⟨71, none, 1, none⟩, ⟨15, none, 1, none⟩] hc498 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨70, (some 70), 1, none⟩, ⟨71, none, 1, none⟩, ⟨15, none, 1, none⟩] 4 hc499 (by decide) hok499

def hc497 : HCert := HCert.tight 3 hc498
theorem hok497 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨70, (some 70), 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc497 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨70, (some 70), 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] 3 hc498 (by decide) hok498

def hc535 : HCert := HCert.splitE 3 4 hc536 hc537
theorem hok535 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 5, none⟩, ⟨72, (some 72), 4, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] hc535 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 5, none⟩, ⟨72, (some 72), 4, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] 3 4 hc536 hc537 (by decide) hok536 hok537

def hc533 : HCert := HCert.splitE 2 4 hc534 hc535
theorem hok533 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 4, none⟩, ⟨72, (some 72), 4, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] hc533 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 4, none⟩, ⟨72, (some 72), 4, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] 2 4 hc534 hc535 (by decide) hok534 hok535

def hc531 : HCert := HCert.splitE 0 5 hc532 hc533
theorem hok531 : checkH holes [⟨2, (some 2), 5, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 4, none⟩, ⟨72, (some 72), 4, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] hc531 = true :=
  @splitE_okH holes [⟨2, (some 2), 5, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 4, none⟩, ⟨72, (some 72), 4, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] 0 5 hc532 hc533 (by decide) hok532 hok533

def hc529 : HCert := HCert.splitE 0 4 hc530 hc531
theorem hok529 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 4, none⟩, ⟨72, (some 72), 4, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] hc529 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 4, none⟩, ⟨72, (some 72), 4, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] 0 4 hc530 hc531 (by decide) hok530 hok531

def hc527 : HCert := HCert.splitE 3 3 hc528 hc529
theorem hok527 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 4, none⟩, ⟨72, (some 72), 3, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] hc527 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 4, none⟩, ⟨72, (some 72), 3, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] 3 3 hc528 hc529 (by decide) hok528 hok529

def hc525 : HCert := HCert.splitE 3 2 hc526 hc527
theorem hok525 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 4, none⟩, ⟨72, (some 72), 2, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] hc525 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 4, none⟩, ⟨72, (some 72), 2, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] 3 2 hc526 hc527 (by decide) hok526 hok527

def hc523 : HCert := HCert.splitE 2 3 hc524 hc525
theorem hok523 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 3, none⟩, ⟨72, (some 72), 2, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] hc523 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 3, none⟩, ⟨72, (some 72), 2, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] 2 3 hc524 hc525 (by decide) hok524 hok525

def hc521 : HCert := HCert.splitE 2 2 hc522 hc523
theorem hok521 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, none⟩, ⟨72, (some 72), 2, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] hc521 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, none⟩, ⟨72, (some 72), 2, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] 2 2 hc522 hc523 (by decide) hok522 hok523

def hc519 : HCert := HCert.splitE 0 3 hc520 hc521
theorem hok519 : checkH holes [⟨2, (some 2), 3, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, none⟩, ⟨72, (some 72), 2, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] hc519 = true :=
  @splitE_okH holes [⟨2, (some 2), 3, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, none⟩, ⟨72, (some 72), 2, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] 0 3 hc520 hc521 (by decide) hok520 hok521

def hc517 : HCert := HCert.splitE 0 2 hc518 hc519
theorem hok517 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, none⟩, ⟨72, (some 72), 2, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] hc517 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, none⟩, ⟨72, (some 72), 2, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] 0 2 hc518 hc519 (by decide) hok518 hok519

def hc515 : HCert := HCert.splitE 3 1 hc516 hc517
theorem hok515 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, none⟩, ⟨72, (some 72), 1, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] hc515 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, none⟩, ⟨72, (some 72), 1, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] 3 1 hc516 hc517 (by decide) hok516 hok517

def hc513 : HCert := HCert.splitE 2 1 hc514 hc515
theorem hok513 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] hc513 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] 2 1 hc514 hc515 (by decide) hok514 hok515

def hc512 : HCert := HCert.splitE 1 1 hc513 hc538
theorem hok512 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] hc512 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] 1 1 hc513 hc538 (by decide) hok513 hok538

def hc510 : HCert := HCert.splitE 0 1 hc511 hc512
theorem hok510 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] hc510 = true :=
  @splitE_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] 0 1 hc511 hc512 (by decide) hok511 hok512

def hc508 : HCert := HCert.splitP 5 81 hc509 hc510
theorem hok508 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨78, none, 1, none⟩, ⟨79, none, 1, none⟩] hc508 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨78, none, 1, none⟩, ⟨79, none, 1, none⟩] 5 81 hc509 hc510 (by decide) hok509 hok510

def hc507 : HCert := HCert.tight 4 hc508
theorem hok507 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨78, none, 1, none⟩, ⟨74, none, 1, none⟩] hc507 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨78, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 hc508 (by decide) hok508

def hc505 : HCert := HCert.splitP 4 77 hc506 hc507
theorem hok505 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨73, none, 1, none⟩, ⟨74, none, 1, none⟩] hc505 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨73, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 77 hc506 hc507 (by decide) hok506 hok507

def hc504 : HCert := HCert.tight 4 hc505
theorem hok504 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨73, none, 1, none⟩, ⟨15, none, 1, none⟩] hc504 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨73, none, 1, none⟩, ⟨15, none, 1, none⟩] 4 hc505 (by decide) hok505

def hc503 : HCert := HCert.tight 3 hc504
theorem hok503 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc503 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] 3 hc504 (by decide) hok504

def hc541 : HCert := HCert.splitP 3 78 hc542 hc543
theorem hok541 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨78, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc541 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨78, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] 3 78 hc542 hc543 (by decide) hok542 hok543

def hc539 : HCert := HCert.splitP 3 77 hc540 hc541
theorem hok539 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨73, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc539 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨73, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] 3 77 hc540 hc541 (by decide) hok540 hok541

def hc502 : HCert := HCert.splitP 3 72 hc503 hc539
theorem hok502 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨72, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc502 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨72, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] 3 72 hc503 hc539 (by decide) hok503 hok539

def hc500 : HCert := HCert.splitP 3 71 hc501 hc502
theorem hok500 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨71, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc500 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨71, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] 3 71 hc501 hc502 (by decide) hok501 hok502

def hc496 : HCert := HCert.splitP 3 70 hc497 hc500
theorem hok496 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨70, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc496 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨70, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] 3 70 hc497 hc500 (by decide) hok497 hok500

def hc494 : HCert := HCert.splitP 3 69 hc495 hc496
theorem hok494 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨67, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc494 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨67, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] 3 69 hc495 hc496 (by decide) hok495 hok496

def hc492 : HCert := HCert.splitP 3 66 hc493 hc494
theorem hok492 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨66, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc492 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨66, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] 3 66 hc493 hc494 (by decide) hok493 hok494

def hc490 : HCert := HCert.splitP 3 65 hc491 hc492
theorem hok490 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨61, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc490 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨61, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] 3 65 hc491 hc492 (by decide) hok491 hok492

def hc486 : HCert := HCert.splitP 3 60 hc487 hc490
theorem hok486 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc486 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] 3 60 hc487 hc490 (by decide) hok487 hok490

def hc484 : HCert := HCert.splitP 3 59 hc485 hc486
theorem hok484 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨59, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc484 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨59, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] 3 59 hc485 hc486 (by decide) hok485 hok486

def hc482 : HCert := HCert.splitP 3 58 hc483 hc484
theorem hok482 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨58, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc482 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨58, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] 3 58 hc483 hc484 (by decide) hok483 hok484

def hc480 : HCert := HCert.splitP 3 57 hc481 hc482
theorem hok480 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨53, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc480 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨53, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] 3 57 hc481 hc482 (by decide) hok481 hok482

def hc476 : HCert := HCert.splitP 3 52 hc477 hc480
theorem hok476 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc476 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] 3 52 hc477 hc480 (by decide) hok477 hok480

def hc474 : HCert := HCert.splitP 3 51 hc475 hc476
theorem hok474 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨47, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc474 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨47, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] 3 51 hc475 hc476 (by decide) hok475 hok476

def hc470 : HCert := HCert.splitP 3 46 hc471 hc474
theorem hok470 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨46, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc470 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨46, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] 3 46 hc471 hc474 (by decide) hok471 hok474

def hc468 : HCert := HCert.splitP 3 45 hc469 hc470
theorem hok468 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨43, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc468 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨43, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] 3 45 hc469 hc470 (by decide) hok469 hok470

def hc464 : HCert := HCert.splitP 3 42 hc465 hc468
theorem hok464 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨42, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc464 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨42, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] 3 42 hc465 hc468 (by decide) hok465 hok468

def hc462 : HCert := HCert.splitP 3 41 hc463 hc464
theorem hok462 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨41, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc462 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨41, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] 3 41 hc463 hc464 (by decide) hok463 hok464

def hc458 : HCert := HCert.splitP 3 40 hc459 hc462
theorem hok458 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨40, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc458 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨40, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] 3 40 hc459 hc462 (by decide) hok459 hok462

def hc456 : HCert := HCert.splitP 3 39 hc457 hc458
theorem hok456 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨37, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc456 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨37, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] 3 39 hc457 hc458 (by decide) hok457 hok458

def hc454 : HCert := HCert.splitP 3 36 hc455 hc456
theorem hok454 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨36, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc454 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨36, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] 3 36 hc455 hc456 (by decide) hok455 hok456

def hc452 : HCert := HCert.splitP 3 35 hc453 hc454
theorem hok452 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨31, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc452 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨31, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] 3 35 hc453 hc454 (by decide) hok453 hok454

def hc450 : HCert := HCert.splitP 3 30 hc451 hc452
theorem hok450 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨30, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc450 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨30, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] 3 30 hc451 hc452 (by decide) hok451 hok452

def hc448 : HCert := HCert.splitP 3 29 hc449 hc450
theorem hok448 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨29, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc448 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨29, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] 3 29 hc449 hc450 (by decide) hok449 hok450

def hc446 : HCert := HCert.splitP 3 28 hc447 hc448
theorem hok446 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨28, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc446 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨28, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] 3 28 hc447 hc448 (by decide) hok447 hok448

def hc444 : HCert := HCert.splitP 3 27 hc445 hc446
theorem hok444 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨23, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc444 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨23, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] 3 27 hc445 hc446 (by decide) hok445 hok446

def hc442 : HCert := HCert.splitP 3 22 hc443 hc444
theorem hok442 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨22, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc442 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨22, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] 3 22 hc443 hc444 (by decide) hok443 hok444

def hc440 : HCert := HCert.splitP 3 21 hc441 hc442
theorem hok440 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨19, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc440 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨19, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] 3 21 hc441 hc442 (by decide) hok441 hok442

def hc438 : HCert := HCert.splitP 3 18 hc439 hc440
theorem hok438 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc438 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] 3 18 hc439 hc440 (by decide) hok439 hok440

def hc436 : HCert := HCert.splitP 3 17 hc437 hc438
theorem hok436 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨17, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc436 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨17, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] 3 17 hc437 hc438 (by decide) hok437 hok438

def hc434 : HCert := HCert.splitP 3 16 hc435 hc436
theorem hok434 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc434 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] 3 16 hc435 hc436 (by decide) hok435 hok436

def hc432 : HCert := HCert.splitP 3 15 hc433 hc434
theorem hok432 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨13, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc432 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨13, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] 3 15 hc433 hc434 (by decide) hok433 hok434

def hc431 : HCert := HCert.tight 4 hc432
theorem hok431 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨13, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨8, none, 1, none⟩] hc431 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨13, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨8, none, 1, none⟩] 4 hc432 (by decide) hok432

def hc430 : HCert := HCert.tight 3 hc431
theorem hok430 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨13, none, 1, none⟩, ⟨7, none, 1, none⟩, ⟨8, none, 1, none⟩] hc430 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨13, none, 1, none⟩, ⟨7, none, 1, none⟩, ⟨8, none, 1, none⟩] 3 hc431 (by decide) hok431

def hc429 : HCert := HCert.tight 2 hc430
theorem hok429 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨6, none, 1, none⟩, ⟨7, none, 1, none⟩, ⟨8, none, 1, none⟩] hc429 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨6, none, 1, none⟩, ⟨7, none, 1, none⟩, ⟨8, none, 1, none⟩] 2 hc430 (by decide) hok430

def hc558 : HCert := HCert.tight 4 hc559
theorem hok558 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨23, none, 1, none⟩, ⟨19, none, 1, none⟩] hc558 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨23, none, 1, none⟩, ⟨19, none, 1, none⟩] 4 hc559 (by decide) hok559

def hc557 : HCert := HCert.tight 3 hc558
theorem hok557 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc557 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 hc558 (by decide) hok558

def hc573 : HCert := HCert.splitE 2 1 hc574 hc575
theorem hok573 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, none, 1, none⟩, ⟨36, none, 1, none⟩] hc573 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, none, 1, none⟩, ⟨36, none, 1, none⟩] 2 1 hc574 hc575 (by decide) hok574 hok575

def hc572 : HCert := HCert.splitE 1 1 hc573 hc576
theorem hok572 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, none, 1, none⟩, ⟨36, none, 1, none⟩] hc572 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, none, 1, none⟩, ⟨36, none, 1, none⟩] 1 1 hc573 hc576 (by decide) hok573 hok576

def hc570 : HCert := HCert.splitE 0 1 hc571 hc572
theorem hok570 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, none, 1, none⟩, ⟨36, none, 1, none⟩] hc570 = true :=
  @splitE_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, none, 1, none⟩, ⟨36, none, 1, none⟩] 0 1 hc571 hc572 (by decide) hok571 hok572

def hc568 : HCert := HCert.splitP 5 35 hc569 hc570
theorem hok568 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, none, 1, none⟩, ⟨31, none, 1, none⟩] hc568 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, none, 1, none⟩, ⟨31, none, 1, none⟩] 5 35 hc569 hc570 (by decide) hok569 hok570

def hc567 : HCert := HCert.tight 4 hc568
theorem hok567 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, none, 1, none⟩, ⟨30, none, 1, none⟩] hc567 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 hc568 (by decide) hok568

def hc565 : HCert := HCert.splitP 4 29 hc566 hc567
theorem hok565 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨29, none, 1, none⟩, ⟨30, none, 1, none⟩] hc565 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨29, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 29 hc566 hc567 (by decide) hok566 hok567

def hc564 : HCert := HCert.tight 4 hc565
theorem hok564 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨29, none, 1, none⟩, ⟨19, none, 1, none⟩] hc564 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨29, none, 1, none⟩, ⟨19, none, 1, none⟩] 4 hc565 (by decide) hok565

def hc563 : HCert := HCert.tight 3 hc564
theorem hok563 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc563 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 hc564 (by decide) hok564

def hc589 : HCert := HCert.tight 4 hc590
theorem hok589 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨40, (some 40), 1, none⟩, ⟨41, none, 1, none⟩, ⟨19, none, 1, none⟩] hc589 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨40, (some 40), 1, none⟩, ⟨41, none, 1, none⟩, ⟨19, none, 1, none⟩] 4 hc590 (by decide) hok590

def hc588 : HCert := HCert.tight 3 hc589
theorem hok588 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨40, (some 40), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc588 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨40, (some 40), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 hc589 (by decide) hok589

def hc671 : HCert := HCert.tight 4 hc672
theorem hok671 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨137, none, 1, none⟩, ⟨19, none, 1, none⟩] hc671 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨137, none, 1, none⟩, ⟨19, none, 1, none⟩] 4 hc672 (by decide) hok672

def hc670 : HCert := HCert.tight 3 hc671
theorem hok670 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc670 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 hc671 (by decide) hok671

def hc677 : HCert := HCert.tight 4 hc678
theorem hok677 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨139, none, 1, none⟩, ⟨19, none, 1, none⟩] hc677 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨139, none, 1, none⟩, ⟨19, none, 1, none⟩] 4 hc678 (by decide) hok678

def hc676 : HCert := HCert.tight 3 hc677
theorem hok676 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc676 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 hc677 (by decide) hok677

def hc683 : HCert := HCert.tight 4 hc684
theorem hok683 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨148, (some 148), 1, none⟩, ⟨149, none, 1, none⟩, ⟨19, none, 1, none⟩] hc683 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨148, (some 148), 1, none⟩, ⟨149, none, 1, none⟩, ⟨19, none, 1, none⟩] 4 hc684 (by decide) hok684

def hc682 : HCert := HCert.tight 3 hc683
theorem hok682 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨148, (some 148), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc682 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨148, (some 148), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 hc683 (by decide) hok683

def hc689 : HCert := HCert.tight 4 hc690
theorem hok689 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨151, none, 1, none⟩, ⟨19, none, 1, none⟩] hc689 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨151, none, 1, none⟩, ⟨19, none, 1, none⟩] 4 hc690 (by decide) hok690

def hc688 : HCert := HCert.tight 3 hc689
theorem hok688 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc688 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 hc689 (by decide) hok689

def hc695 : HCert := HCert.tight 4 hc696
theorem hok695 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨156, (some 156), 1, none⟩, ⟨157, none, 1, none⟩, ⟨19, none, 1, none⟩] hc695 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨156, (some 156), 1, none⟩, ⟨157, none, 1, none⟩, ⟨19, none, 1, none⟩] 4 hc696 (by decide) hok696

def hc694 : HCert := HCert.tight 3 hc695
theorem hok694 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨156, (some 156), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc694 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨156, (some 156), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 hc695 (by decide) hok695

def hc701 : HCert := HCert.tight 4 hc702
theorem hok701 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨163, none, 1, none⟩, ⟨19, none, 1, none⟩] hc701 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨163, none, 1, none⟩, ⟨19, none, 1, none⟩] 4 hc702 (by decide) hok702

def hc700 : HCert := HCert.tight 3 hc701
theorem hok700 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc700 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 hc701 (by decide) hok701

def hc707 : HCert := HCert.tight 4 hc708
theorem hok707 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨167, none, 1, none⟩, ⟨19, none, 1, none⟩] hc707 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨167, none, 1, none⟩, ⟨19, none, 1, none⟩] 4 hc708 (by decide) hok708

def hc706 : HCert := HCert.tight 3 hc707
theorem hok706 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc706 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 hc707 (by decide) hok707

def hc713 : HCert := HCert.tight 4 hc714
theorem hok713 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨173, none, 1, none⟩, ⟨19, none, 1, none⟩] hc713 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨173, none, 1, none⟩, ⟨19, none, 1, none⟩] 4 hc714 (by decide) hok714

def hc712 : HCert := HCert.tight 3 hc713
theorem hok712 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc712 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 hc713 (by decide) hok713

def hc719 : HCert := HCert.tight 4 hc720
theorem hok719 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨178, (some 178), 1, none⟩, ⟨179, none, 1, none⟩, ⟨19, none, 1, none⟩] hc719 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨178, (some 178), 1, none⟩, ⟨179, none, 1, none⟩, ⟨19, none, 1, none⟩] 4 hc720 (by decide) hok720

def hc718 : HCert := HCert.tight 3 hc719
theorem hok718 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨178, (some 178), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc718 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨178, (some 178), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 hc719 (by decide) hok719

def hc725 : HCert := HCert.tight 4 hc726
theorem hok725 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨180, (some 180), 1, none⟩, ⟨181, none, 1, none⟩, ⟨19, none, 1, none⟩] hc725 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨180, (some 180), 1, none⟩, ⟨181, none, 1, none⟩, ⟨19, none, 1, none⟩] 4 hc726 (by decide) hok726

def hc724 : HCert := HCert.tight 3 hc725
theorem hok724 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨180, (some 180), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc724 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨180, (some 180), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 hc725 (by decide) hok725

def hc731 : HCert := HCert.tight 4 hc732
theorem hok731 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨191, none, 1, none⟩, ⟨19, none, 1, none⟩] hc731 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨191, none, 1, none⟩, ⟨19, none, 1, none⟩] 4 hc732 (by decide) hok732

def hc730 : HCert := HCert.tight 3 hc731
theorem hok730 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc730 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 hc731 (by decide) hok731

def hc737 : HCert := HCert.tight 4 hc738
theorem hok737 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨192, (some 192), 1, none⟩, ⟨193, none, 1, none⟩, ⟨19, none, 1, none⟩] hc737 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨192, (some 192), 1, none⟩, ⟨193, none, 1, none⟩, ⟨19, none, 1, none⟩] 4 hc738 (by decide) hok738

def hc736 : HCert := HCert.tight 3 hc737
theorem hok736 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨192, (some 192), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc736 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨192, (some 192), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 hc737 (by decide) hok737

def hc743 : HCert := HCert.tight 4 hc744
theorem hok743 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨196, (some 196), 1, none⟩, ⟨197, none, 1, none⟩, ⟨19, none, 1, none⟩] hc743 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨196, (some 196), 1, none⟩, ⟨197, none, 1, none⟩, ⟨19, none, 1, none⟩] 4 hc744 (by decide) hok744

def hc742 : HCert := HCert.tight 3 hc743
theorem hok742 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨196, (some 196), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc742 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨196, (some 196), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 hc743 (by decide) hok743

def hc749 : HCert := HCert.tight 4 hc750
theorem hok749 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨198, (some 198), 1, none⟩, ⟨199, none, 1, none⟩, ⟨19, none, 1, none⟩] hc749 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨198, (some 198), 1, none⟩, ⟨199, none, 1, none⟩, ⟨19, none, 1, none⟩] 4 hc750 (by decide) hok750

def hc748 : HCert := HCert.tight 3 hc749
theorem hok748 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨198, (some 198), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc748 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨198, (some 198), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 hc749 (by decide) hok749

def hc754 : HCert := HCert.tight 4 hc755
theorem hok754 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨200, none, 1, none⟩, ⟨201, none, 1, none⟩, ⟨19, none, 1, none⟩] hc754 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨200, none, 1, none⟩, ⟨201, none, 1, none⟩, ⟨19, none, 1, none⟩] 4 hc755 (by decide) hok755

def hc753 : HCert := HCert.tight 3 hc754
theorem hok753 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨200, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc753 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨200, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 hc754 (by decide) hok754

def hc751 : HCert := HCert.splitP 3 199 hc752 hc753
theorem hok751 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨199, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc751 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨199, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 199 hc752 hc753 (by decide) hok752 hok753

def hc747 : HCert := HCert.splitP 3 198 hc748 hc751
theorem hok747 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨198, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc747 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨198, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 198 hc748 hc751 (by decide) hok748 hok751

def hc745 : HCert := HCert.splitP 3 197 hc746 hc747
theorem hok745 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨197, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc745 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨197, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 197 hc746 hc747 (by decide) hok746 hok747

def hc741 : HCert := HCert.splitP 3 196 hc742 hc745
theorem hok741 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨196, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc741 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨196, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 196 hc742 hc745 (by decide) hok742 hok745

def hc739 : HCert := HCert.splitP 3 195 hc740 hc741
theorem hok739 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨193, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc739 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨193, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 195 hc740 hc741 (by decide) hok740 hok741

def hc735 : HCert := HCert.splitP 3 192 hc736 hc739
theorem hok735 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨192, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc735 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨192, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 192 hc736 hc739 (by decide) hok736 hok739

def hc733 : HCert := HCert.splitP 3 191 hc734 hc735
theorem hok733 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨191, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc733 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨191, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 191 hc734 hc735 (by decide) hok734 hok735

def hc729 : HCert := HCert.splitP 3 190 hc730 hc733
theorem hok729 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc729 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 190 hc730 hc733 (by decide) hok730 hok733

def hc727 : HCert := HCert.splitP 3 189 hc728 hc729
theorem hok727 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨181, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc727 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨181, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 189 hc728 hc729 (by decide) hok728 hok729

def hc723 : HCert := HCert.splitP 3 180 hc724 hc727
theorem hok723 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨180, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc723 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨180, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 180 hc724 hc727 (by decide) hok724 hok727

def hc721 : HCert := HCert.splitP 3 179 hc722 hc723
theorem hok721 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨179, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc721 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨179, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 179 hc722 hc723 (by decide) hok722 hok723

def hc717 : HCert := HCert.splitP 3 178 hc718 hc721
theorem hok717 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨178, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc717 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨178, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 178 hc718 hc721 (by decide) hok718 hok721

def hc715 : HCert := HCert.splitP 3 177 hc716 hc717
theorem hok715 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨173, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc715 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨173, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 177 hc716 hc717 (by decide) hok716 hok717

def hc711 : HCert := HCert.splitP 3 172 hc712 hc715
theorem hok711 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨172, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc711 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨172, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 172 hc712 hc715 (by decide) hok712 hok715

def hc709 : HCert := HCert.splitP 3 171 hc710 hc711
theorem hok709 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨167, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc709 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨167, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 171 hc710 hc711 (by decide) hok710 hok711

def hc705 : HCert := HCert.splitP 3 166 hc706 hc709
theorem hok705 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨166, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc705 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨166, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 166 hc706 hc709 (by decide) hok706 hok709

def hc703 : HCert := HCert.splitP 3 165 hc704 hc705
theorem hok703 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨163, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc703 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨163, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 165 hc704 hc705 (by decide) hok704 hok705

def hc699 : HCert := HCert.splitP 3 162 hc700 hc703
theorem hok699 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨162, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc699 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨162, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 162 hc700 hc703 (by decide) hok700 hok703

def hc697 : HCert := HCert.splitP 3 161 hc698 hc699
theorem hok697 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨157, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc697 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨157, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 161 hc698 hc699 (by decide) hok698 hok699

def hc693 : HCert := HCert.splitP 3 156 hc694 hc697
theorem hok693 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨156, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc693 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨156, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 156 hc694 hc697 (by decide) hok694 hok697

def hc691 : HCert := HCert.splitP 3 155 hc692 hc693
theorem hok691 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨151, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc691 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨151, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 155 hc692 hc693 (by decide) hok692 hok693

def hc687 : HCert := HCert.splitP 3 150 hc688 hc691
theorem hok687 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨150, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc687 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨150, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 150 hc688 hc691 (by decide) hok688 hok691

def hc685 : HCert := HCert.splitP 3 149 hc686 hc687
theorem hok685 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨149, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc685 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨149, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 149 hc686 hc687 (by decide) hok686 hok687

def hc681 : HCert := HCert.splitP 3 148 hc682 hc685
theorem hok681 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨148, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc681 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨148, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 148 hc682 hc685 (by decide) hok682 hok685

def hc679 : HCert := HCert.splitP 3 147 hc680 hc681
theorem hok679 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨139, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc679 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨139, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 147 hc680 hc681 (by decide) hok680 hok681

def hc675 : HCert := HCert.splitP 3 138 hc676 hc679
theorem hok675 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨138, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc675 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨138, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 138 hc676 hc679 (by decide) hok676 hok679

def hc673 : HCert := HCert.splitP 3 137 hc674 hc675
theorem hok673 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨137, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc673 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨137, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 137 hc674 hc675 (by decide) hok674 hok675

def hc669 : HCert := HCert.splitP 3 136 hc670 hc673
theorem hok669 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨136, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc669 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨136, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 136 hc670 hc673 (by decide) hok670 hok673

def hc667 : HCert := HCert.splitP 3 135 hc668 hc669
theorem hok667 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨131, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc667 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨131, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 135 hc668 hc669 (by decide) hok668 hok669

def hc665 : HCert := HCert.splitP 3 130 hc666 hc667
theorem hok665 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨130, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc665 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨130, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 130 hc666 hc667 (by decide) hok666 hok667

def hc663 : HCert := HCert.splitP 3 129 hc664 hc665
theorem hok663 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨127, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc663 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨127, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 129 hc664 hc665 (by decide) hok664 hok665

def hc661 : HCert := HCert.splitP 3 126 hc662 hc663
theorem hok661 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨126, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc661 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨126, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 126 hc662 hc663 (by decide) hok662 hok663

def hc659 : HCert := HCert.splitP 3 125 hc660 hc661
theorem hok659 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨113, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc659 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨113, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 125 hc660 hc661 (by decide) hok660 hok661

def hc657 : HCert := HCert.splitP 3 112 hc658 hc659
theorem hok657 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨112, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc657 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨112, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 112 hc658 hc659 (by decide) hok658 hok659

def hc655 : HCert := HCert.splitP 3 111 hc656 hc657
theorem hok655 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨109, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc655 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨109, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 111 hc656 hc657 (by decide) hok656 hok657

def hc653 : HCert := HCert.splitP 3 108 hc654 hc655
theorem hok653 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨108, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc653 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨108, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 108 hc654 hc655 (by decide) hok654 hok655

def hc651 : HCert := HCert.splitP 3 107 hc652 hc653
theorem hok651 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨107, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc651 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨107, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 107 hc652 hc653 (by decide) hok652 hok653

def hc649 : HCert := HCert.splitP 3 106 hc650 hc651
theorem hok649 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨106, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc649 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨106, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 106 hc650 hc651 (by decide) hok650 hok651

def hc647 : HCert := HCert.splitP 3 105 hc648 hc649
theorem hok647 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨103, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc647 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨103, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 105 hc648 hc649 (by decide) hok648 hok649

def hc645 : HCert := HCert.splitP 3 102 hc646 hc647
theorem hok645 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨102, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc645 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨102, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 102 hc646 hc647 (by decide) hok646 hok647

def hc643 : HCert := HCert.splitP 3 101 hc644 hc645
theorem hok643 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨101, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc643 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨101, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 101 hc644 hc645 (by decide) hok644 hok645

def hc641 : HCert := HCert.splitP 3 100 hc642 hc643
theorem hok641 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨100, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc641 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨100, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 100 hc642 hc643 (by decide) hok642 hok643

def hc639 : HCert := HCert.splitP 3 99 hc640 hc641
theorem hok639 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨97, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc639 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨97, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 99 hc640 hc641 (by decide) hok640 hok641

def hc637 : HCert := HCert.splitP 3 96 hc638 hc639
theorem hok637 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨96, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc637 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨96, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 96 hc638 hc639 (by decide) hok638 hok639

def hc635 : HCert := HCert.splitP 3 95 hc636 hc637
theorem hok635 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨89, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc635 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨89, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 95 hc636 hc637 (by decide) hok636 hok637

def hc633 : HCert := HCert.splitP 3 88 hc634 hc635
theorem hok633 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨88, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc633 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨88, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 88 hc634 hc635 (by decide) hok634 hok635

def hc631 : HCert := HCert.splitP 3 87 hc632 hc633
theorem hok631 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨83, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc631 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨83, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 87 hc632 hc633 (by decide) hok632 hok633

def hc629 : HCert := HCert.splitP 3 82 hc630 hc631
theorem hok629 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨82, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc629 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨82, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 82 hc630 hc631 (by decide) hok630 hok631

def hc627 : HCert := HCert.splitP 3 81 hc628 hc629
theorem hok627 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨79, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc627 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨79, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 81 hc628 hc629 (by decide) hok628 hok629

def hc625 : HCert := HCert.splitP 3 78 hc626 hc627
theorem hok625 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨78, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc625 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨78, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 78 hc626 hc627 (by decide) hok626 hok627

def hc623 : HCert := HCert.splitP 3 77 hc624 hc625
theorem hok623 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨73, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc623 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨73, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 77 hc624 hc625 (by decide) hok624 hok625

def hc621 : HCert := HCert.splitP 3 72 hc622 hc623
theorem hok621 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨72, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc621 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨72, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 72 hc622 hc623 (by decide) hok622 hok623

def hc619 : HCert := HCert.splitP 3 71 hc620 hc621
theorem hok619 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨71, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc619 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨71, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 71 hc620 hc621 (by decide) hok620 hok621

def hc617 : HCert := HCert.splitP 3 70 hc618 hc619
theorem hok617 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨70, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc617 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨70, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 70 hc618 hc619 (by decide) hok618 hok619

def hc615 : HCert := HCert.splitP 3 69 hc616 hc617
theorem hok615 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨67, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc615 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨67, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 69 hc616 hc617 (by decide) hok616 hok617

def hc613 : HCert := HCert.splitP 3 66 hc614 hc615
theorem hok613 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨66, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc613 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨66, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 66 hc614 hc615 (by decide) hok614 hok615

def hc611 : HCert := HCert.splitP 3 65 hc612 hc613
theorem hok611 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨61, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc611 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨61, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 65 hc612 hc613 (by decide) hok612 hok613

def hc609 : HCert := HCert.splitP 3 60 hc610 hc611
theorem hok609 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨60, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc609 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨60, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 60 hc610 hc611 (by decide) hok610 hok611

def hc607 : HCert := HCert.splitP 3 59 hc608 hc609
theorem hok607 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨59, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc607 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨59, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 59 hc608 hc609 (by decide) hok608 hok609

def hc605 : HCert := HCert.splitP 3 58 hc606 hc607
theorem hok605 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨58, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc605 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨58, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 58 hc606 hc607 (by decide) hok606 hok607

def hc603 : HCert := HCert.splitP 3 57 hc604 hc605
theorem hok603 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨53, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc603 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨53, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 57 hc604 hc605 (by decide) hok604 hok605

def hc601 : HCert := HCert.splitP 3 52 hc602 hc603
theorem hok601 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨52, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc601 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨52, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 52 hc602 hc603 (by decide) hok602 hok603

def hc599 : HCert := HCert.splitP 3 51 hc600 hc601
theorem hok599 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨47, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc599 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨47, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 51 hc600 hc601 (by decide) hok600 hok601

def hc597 : HCert := HCert.splitP 3 46 hc598 hc599
theorem hok597 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨46, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc597 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨46, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 46 hc598 hc599 (by decide) hok598 hok599

def hc595 : HCert := HCert.splitP 3 45 hc596 hc597
theorem hok595 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨43, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc595 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨43, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 45 hc596 hc597 (by decide) hok596 hok597

def hc593 : HCert := HCert.splitP 3 42 hc594 hc595
theorem hok593 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨42, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc593 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨42, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 42 hc594 hc595 (by decide) hok594 hok595

def hc591 : HCert := HCert.splitP 3 41 hc592 hc593
theorem hok591 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨41, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc591 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨41, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 41 hc592 hc593 (by decide) hok592 hok593

def hc587 : HCert := HCert.splitP 3 40 hc588 hc591
theorem hok587 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨40, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc587 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨40, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 40 hc588 hc591 (by decide) hok588 hok591

def hc585 : HCert := HCert.splitP 3 39 hc586 hc587
theorem hok585 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨37, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc585 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨37, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 39 hc586 hc587 (by decide) hok586 hok587

def hc583 : HCert := HCert.splitP 3 36 hc584 hc585
theorem hok583 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨36, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc583 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨36, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 36 hc584 hc585 (by decide) hok584 hok585

def hc581 : HCert := HCert.splitP 3 35 hc582 hc583
theorem hok581 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨31, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc581 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨31, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 35 hc582 hc583 (by decide) hok582 hok583

def hc579 : HCert := HCert.splitP 3 30 hc580 hc581
theorem hok579 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨30, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc579 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨30, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 30 hc580 hc581 (by decide) hok580 hok581

def hc577 : HCert := HCert.splitP 3 29 hc578 hc579
theorem hok577 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨29, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc577 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨29, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 29 hc578 hc579 (by decide) hok578 hok579

def hc562 : HCert := HCert.splitP 3 28 hc563 hc577
theorem hok562 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨28, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc562 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨28, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 28 hc563 hc577 (by decide) hok563 hok577

def hc560 : HCert := HCert.splitP 3 27 hc561 hc562
theorem hok560 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨23, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc560 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨23, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 27 hc561 hc562 (by decide) hok561 hok562

def hc556 : HCert := HCert.splitP 3 22 hc557 hc560
theorem hok556 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc556 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 22 hc557 hc560 (by decide) hok557 hok560

def hc554 : HCert := HCert.splitP 3 21 hc555 hc556
theorem hok554 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨19, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc554 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨19, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 21 hc555 hc556 (by decide) hok555 hok556

def hc552 : HCert := HCert.splitP 3 18 hc553 hc554
theorem hok552 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨18, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc552 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨18, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 18 hc553 hc554 (by decide) hok553 hok554

def hc550 : HCert := HCert.splitP 3 17 hc551 hc552
theorem hok550 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨17, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc550 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨17, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 17 hc551 hc552 (by decide) hok551 hok552

def hc549 : HCert := HCert.tight 4 hc550
theorem hok549 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨17, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨8, none, 1, none⟩] hc549 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨17, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨8, none, 1, none⟩] 4 hc550 (by decide) hok550

def hc548 : HCert := HCert.tight 3 hc549
theorem hok548 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨17, none, 1, none⟩, ⟨7, none, 1, none⟩, ⟨8, none, 1, none⟩] hc548 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨17, none, 1, none⟩, ⟨7, none, 1, none⟩, ⟨8, none, 1, none⟩] 3 hc549 (by decide) hok549

def hc547 : HCert := HCert.tight 2 hc548
theorem hok547 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨6, none, 1, none⟩, ⟨7, none, 1, none⟩, ⟨8, none, 1, none⟩] hc547 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨6, none, 1, none⟩, ⟨7, none, 1, none⟩, ⟨8, none, 1, none⟩] 2 hc548 (by decide) hok548

def hc844 : HCert := HCert.splitE 4 1 hc845 hc846
theorem hok844 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨148, (some 148), 1, none⟩, ⟨150, none, 1, none⟩] hc844 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨148, (some 148), 1, none⟩, ⟨150, none, 1, none⟩] 4 1 hc845 hc846 (by decide) hok845 hok846

def hc843 : HCert := HCert.splitP 4 148 hc844 hc847
theorem hok843 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨148, (some 149), 1, none⟩, ⟨150, none, 1, none⟩] hc843 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨148, (some 149), 1, none⟩, ⟨150, none, 1, none⟩] 4 148 hc844 hc847 (by decide) hok844 hok847

def hc842 : HCert := HCert.splitP 4 149 hc843 hc848
theorem hok842 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨148, (some 150), 1, none⟩, ⟨150, none, 1, none⟩] hc842 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨148, (some 150), 1, none⟩, ⟨150, none, 1, none⟩] 4 149 hc843 hc848 (by decide) hok843 hok848

def hc840 : HCert := HCert.splitP 5 149 hc841 hc842
theorem hok840 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨148, (some 150), 1, none⟩, ⟨149, none, 1, none⟩] hc840 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨148, (some 150), 1, none⟩, ⟨149, none, 1, none⟩] 5 149 hc841 hc842 (by decide) hok841 hok842

def hc839 : HCert := HCert.tight 4 hc840
theorem hok839 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨148, (some 150), 1, none⟩, ⟨140, none, 1, none⟩] hc839 = true :=
  @tight_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨148, (some 150), 1, none⟩, ⟨140, none, 1, none⟩] 4 hc840 (by decide) hok840

def hc837 : HCert := HCert.splitP 4 147 hc838 hc839
theorem hok837 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨139, (some 150), 1, none⟩, ⟨140, none, 1, none⟩] hc837 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨139, (some 150), 1, none⟩, ⟨140, none, 1, none⟩] 4 147 hc838 hc839 (by decide) hok838 hok839

def hc836 : HCert := HCert.tight 4 hc837
theorem hok836 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨139, (some 150), 1, none⟩, ⟨130, none, 1, none⟩] hc836 = true :=
  @tight_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨139, (some 150), 1, none⟩, ⟨130, none, 1, none⟩] 4 hc837 (by decide) hok837

def hc834 : HCert := HCert.splitP 4 138 hc835 hc836
theorem hok834 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨126, (some 150), 1, none⟩, ⟨130, none, 1, none⟩] hc834 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨126, (some 150), 1, none⟩, ⟨130, none, 1, none⟩] 4 138 hc835 hc836 (by decide) hok835 hok836

def hc833 : HCert := HCert.splitP 4 150 hc834 hc849
theorem hok833 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨126, (some 153), 1, none⟩, ⟨130, none, 1, none⟩] hc833 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨126, (some 153), 1, none⟩, ⟨130, none, 1, none⟩] 4 150 hc834 hc849 (by decide) hok834 hok849

def hc832 : HCert := HCert.splitP 4 153 hc833 hc850
theorem hok832 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨126, (some 180), 1, none⟩, ⟨130, none, 1, none⟩] hc832 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨126, (some 180), 1, none⟩, ⟨130, none, 1, none⟩] 4 153 hc833 hc850 (by decide) hok833 hok850

def hc831 : HCert := HCert.splitP 4 180 hc832 hc851
theorem hok831 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨126, (some 188), 1, none⟩, ⟨130, none, 1, none⟩] hc831 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨126, (some 188), 1, none⟩, ⟨130, none, 1, none⟩] 4 180 hc832 hc851 (by decide) hok832 hok851

def hc830 : HCert := HCert.splitP 4 188 hc831 hc852
theorem hok830 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨126, (some 250), 1, none⟩, ⟨130, none, 1, none⟩] hc830 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨126, (some 250), 1, none⟩, ⟨130, none, 1, none⟩] 4 188 hc831 hc852 (by decide) hok831 hok852

def hc829 : HCert := HCert.splitP 4 250 hc830 hc853
theorem hok829 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨126, (some 253), 1, none⟩, ⟨130, none, 1, none⟩] hc829 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨126, (some 253), 1, none⟩, ⟨130, none, 1, none⟩] 4 250 hc830 hc853 (by decide) hok830 hok853

def hc828 : HCert := HCert.splitP 4 253 hc829 hc854
theorem hok828 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨126, none, 1, none⟩, ⟨130, none, 1, none⟩] hc828 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨126, none, 1, none⟩, ⟨130, none, 1, none⟩] 4 253 hc829 hc854 (by decide) hok829 hok854

def hc826 : HCert := HCert.splitP 5 129 hc827 hc828
theorem hok826 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨126, none, 1, none⟩, ⟨127, none, 1, none⟩] hc826 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨126, none, 1, none⟩, ⟨127, none, 1, none⟩] 5 129 hc827 hc828 (by decide) hok827 hok828

def hc825 : HCert := HCert.tight 4 hc826
theorem hok825 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨126, none, 1, none⟩, ⟨119, none, 1, none⟩] hc825 = true :=
  @tight_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨126, none, 1, none⟩, ⟨119, none, 1, none⟩] 4 hc826 (by decide) hok826

def hc823 : HCert := HCert.splitP 4 125 hc824 hc825
theorem hok823 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨118, none, 1, none⟩, ⟨119, none, 1, none⟩] hc823 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨118, none, 1, none⟩, ⟨119, none, 1, none⟩] 4 125 hc824 hc825 (by decide) hok824 hok825

def hc822 : HCert := HCert.tight 4 hc823
theorem hok822 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨118, none, 1, none⟩, ⟨60, none, 1, none⟩] hc822 = true :=
  @tight_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨118, none, 1, none⟩, ⟨60, none, 1, none⟩] 4 hc823 (by decide) hok823

def hc820 : HCert := HCert.splitP 4 117 hc821 hc822
theorem hok820 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨58, none, 1, none⟩, ⟨60, none, 1, none⟩] hc820 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨58, none, 1, none⟩, ⟨60, none, 1, none⟩] 4 117 hc821 hc822 (by decide) hok821 hok822

def hc818 : HCert := HCert.splitP 5 59 hc819 hc820
theorem hok818 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨58, none, 1, none⟩, ⟨59, none, 1, none⟩] hc818 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨58, none, 1, none⟩, ⟨59, none, 1, none⟩] 5 59 hc819 hc820 (by decide) hok819 hok820

def hc817 : HCert := HCert.tight 4 hc818
theorem hok817 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨58, none, 1, none⟩, ⟨30, none, 1, none⟩] hc817 = true :=
  @tight_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨58, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 hc818 (by decide) hok818

def hc815 : HCert := HCert.splitP 4 57 hc816 hc817
theorem hok815 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨28, none, 1, none⟩, ⟨30, none, 1, none⟩] hc815 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨28, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 57 hc816 hc817 (by decide) hok816 hok817

def hc813 : HCert := HCert.splitE 3 7 hc814 hc815
theorem hok813 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 8, none⟩, ⟨22, (some 22), 7, none⟩, ⟨28, none, 1, none⟩, ⟨30, none, 1, none⟩] hc813 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 8, none⟩, ⟨22, (some 22), 7, none⟩, ⟨28, none, 1, none⟩, ⟨30, none, 1, none⟩] 3 7 hc814 hc815 (by decide) hok814 hok815

def hc811 : HCert := HCert.splitE 3 6 hc812 hc813
theorem hok811 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 8, none⟩, ⟨22, (some 22), 6, none⟩, ⟨28, none, 1, none⟩, ⟨30, none, 1, none⟩] hc811 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 8, none⟩, ⟨22, (some 22), 6, none⟩, ⟨28, none, 1, none⟩, ⟨30, none, 1, none⟩] 3 6 hc812 hc813 (by decide) hok812 hok813

def hc809 : HCert := HCert.splitE 2 7 hc810 hc811
theorem hok809 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 7, none⟩, ⟨22, (some 22), 6, none⟩, ⟨28, none, 1, none⟩, ⟨30, none, 1, none⟩] hc809 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 7, none⟩, ⟨22, (some 22), 6, none⟩, ⟨28, none, 1, none⟩, ⟨30, none, 1, none⟩] 2 7 hc810 hc811 (by decide) hok810 hok811

def hc807 : HCert := HCert.splitE 2 6 hc808 hc809
theorem hok807 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 6, none⟩, ⟨22, (some 22), 6, none⟩, ⟨28, none, 1, none⟩, ⟨30, none, 1, none⟩] hc807 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 6, none⟩, ⟨22, (some 22), 6, none⟩, ⟨28, none, 1, none⟩, ⟨30, none, 1, none⟩] 2 6 hc808 hc809 (by decide) hok808 hok809

def hc805 : HCert := HCert.splitE 0 7 hc806 hc807
theorem hok805 : checkH holes [⟨2, (some 2), 7, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 6, none⟩, ⟨22, (some 22), 6, none⟩, ⟨28, none, 1, none⟩, ⟨30, none, 1, none⟩] hc805 = true :=
  @splitE_okH holes [⟨2, (some 2), 7, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 6, none⟩, ⟨22, (some 22), 6, none⟩, ⟨28, none, 1, none⟩, ⟨30, none, 1, none⟩] 0 7 hc806 hc807 (by decide) hok806 hok807

def hc803 : HCert := HCert.splitE 0 6 hc804 hc805
theorem hok803 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 6, none⟩, ⟨22, (some 22), 6, none⟩, ⟨28, none, 1, none⟩, ⟨30, none, 1, none⟩] hc803 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 6, none⟩, ⟨22, (some 22), 6, none⟩, ⟨28, none, 1, none⟩, ⟨30, none, 1, none⟩] 0 6 hc804 hc805 (by decide) hok804 hok805

def hc801 : HCert := HCert.splitE 3 5 hc802 hc803
theorem hok801 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 6, none⟩, ⟨22, (some 22), 5, none⟩, ⟨28, none, 1, none⟩, ⟨30, none, 1, none⟩] hc801 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 6, none⟩, ⟨22, (some 22), 5, none⟩, ⟨28, none, 1, none⟩, ⟨30, none, 1, none⟩] 3 5 hc802 hc803 (by decide) hok802 hok803

def hc799 : HCert := HCert.splitE 3 4 hc800 hc801
theorem hok799 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 6, none⟩, ⟨22, (some 22), 4, none⟩, ⟨28, none, 1, none⟩, ⟨30, none, 1, none⟩] hc799 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 6, none⟩, ⟨22, (some 22), 4, none⟩, ⟨28, none, 1, none⟩, ⟨30, none, 1, none⟩] 3 4 hc800 hc801 (by decide) hok800 hok801

def hc797 : HCert := HCert.splitE 2 5 hc798 hc799
theorem hok797 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 5, none⟩, ⟨22, (some 22), 4, none⟩, ⟨28, none, 1, none⟩, ⟨30, none, 1, none⟩] hc797 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 5, none⟩, ⟨22, (some 22), 4, none⟩, ⟨28, none, 1, none⟩, ⟨30, none, 1, none⟩] 2 5 hc798 hc799 (by decide) hok798 hok799

def hc795 : HCert := HCert.splitE 2 4 hc796 hc797
theorem hok795 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 4, none⟩, ⟨22, (some 22), 4, none⟩, ⟨28, none, 1, none⟩, ⟨30, none, 1, none⟩] hc795 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 4, none⟩, ⟨22, (some 22), 4, none⟩, ⟨28, none, 1, none⟩, ⟨30, none, 1, none⟩] 2 4 hc796 hc797 (by decide) hok796 hok797

def hc793 : HCert := HCert.splitE 0 5 hc794 hc795
theorem hok793 : checkH holes [⟨2, (some 2), 5, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 4, none⟩, ⟨22, (some 22), 4, none⟩, ⟨28, none, 1, none⟩, ⟨30, none, 1, none⟩] hc793 = true :=
  @splitE_okH holes [⟨2, (some 2), 5, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 4, none⟩, ⟨22, (some 22), 4, none⟩, ⟨28, none, 1, none⟩, ⟨30, none, 1, none⟩] 0 5 hc794 hc795 (by decide) hok794 hok795

def hc791 : HCert := HCert.splitE 0 4 hc792 hc793
theorem hok791 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 4, none⟩, ⟨22, (some 22), 4, none⟩, ⟨28, none, 1, none⟩, ⟨30, none, 1, none⟩] hc791 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 4, none⟩, ⟨22, (some 22), 4, none⟩, ⟨28, none, 1, none⟩, ⟨30, none, 1, none⟩] 0 4 hc792 hc793 (by decide) hok792 hok793

def hc789 : HCert := HCert.splitE 3 3 hc790 hc791
theorem hok789 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 4, none⟩, ⟨22, (some 22), 3, none⟩, ⟨28, none, 1, none⟩, ⟨30, none, 1, none⟩] hc789 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 4, none⟩, ⟨22, (some 22), 3, none⟩, ⟨28, none, 1, none⟩, ⟨30, none, 1, none⟩] 3 3 hc790 hc791 (by decide) hok790 hok791

def hc787 : HCert := HCert.splitE 3 2 hc788 hc789
theorem hok787 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 4, none⟩, ⟨22, (some 22), 2, none⟩, ⟨28, none, 1, none⟩, ⟨30, none, 1, none⟩] hc787 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 4, none⟩, ⟨22, (some 22), 2, none⟩, ⟨28, none, 1, none⟩, ⟨30, none, 1, none⟩] 3 2 hc788 hc789 (by decide) hok788 hok789

def hc785 : HCert := HCert.splitE 2 3 hc786 hc787
theorem hok785 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 3, none⟩, ⟨22, (some 22), 2, none⟩, ⟨28, none, 1, none⟩, ⟨30, none, 1, none⟩] hc785 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 3, none⟩, ⟨22, (some 22), 2, none⟩, ⟨28, none, 1, none⟩, ⟨30, none, 1, none⟩] 2 3 hc786 hc787 (by decide) hok786 hok787

def hc783 : HCert := HCert.splitE 2 2 hc784 hc785
theorem hok783 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 2, none⟩, ⟨22, (some 22), 2, none⟩, ⟨28, none, 1, none⟩, ⟨30, none, 1, none⟩] hc783 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 2, none⟩, ⟨22, (some 22), 2, none⟩, ⟨28, none, 1, none⟩, ⟨30, none, 1, none⟩] 2 2 hc784 hc785 (by decide) hok784 hok785

def hc781 : HCert := HCert.splitE 0 3 hc782 hc783
theorem hok781 : checkH holes [⟨2, (some 2), 3, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 2, none⟩, ⟨22, (some 22), 2, none⟩, ⟨28, none, 1, none⟩, ⟨30, none, 1, none⟩] hc781 = true :=
  @splitE_okH holes [⟨2, (some 2), 3, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 2, none⟩, ⟨22, (some 22), 2, none⟩, ⟨28, none, 1, none⟩, ⟨30, none, 1, none⟩] 0 3 hc782 hc783 (by decide) hok782 hok783

def hc779 : HCert := HCert.splitE 0 2 hc780 hc781
theorem hok779 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 2, none⟩, ⟨22, (some 22), 2, none⟩, ⟨28, none, 1, none⟩, ⟨30, none, 1, none⟩] hc779 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨18, (some 18), 2, none⟩, ⟨22, (some 22), 2, none⟩, ⟨28, none, 1, none⟩, ⟨30, none, 1, none⟩] 0 2 hc780 hc781 (by decide) hok780 hok781

def hc778 : HCert := HCert.splitE 1 1 hc779 hc855
theorem hok778 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 2, none⟩, ⟨22, (some 22), 2, none⟩, ⟨28, none, 1, none⟩, ⟨30, none, 1, none⟩] hc778 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 2, none⟩, ⟨22, (some 22), 2, none⟩, ⟨28, none, 1, none⟩, ⟨30, none, 1, none⟩] 1 1 hc779 hc855 (by decide) hok779 hok855

def hc776 : HCert := HCert.splitE 3 1 hc777 hc778
theorem hok776 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 2, none⟩, ⟨22, (some 22), 1, none⟩, ⟨28, none, 1, none⟩, ⟨30, none, 1, none⟩] hc776 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 2, none⟩, ⟨22, (some 22), 1, none⟩, ⟨28, none, 1, none⟩, ⟨30, none, 1, none⟩] 3 1 hc777 hc778 (by decide) hok777 hok778

def hc774 : HCert := HCert.splitE 2 1 hc775 hc776
theorem hok774 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨28, none, 1, none⟩, ⟨30, none, 1, none⟩] hc774 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨28, none, 1, none⟩, ⟨30, none, 1, none⟩] 2 1 hc775 hc776 (by decide) hok775 hok776

def hc772 : HCert := HCert.splitE 0 1 hc773 hc774
theorem hok772 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨28, none, 1, none⟩, ⟨30, none, 1, none⟩] hc772 = true :=
  @splitE_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨28, none, 1, none⟩, ⟨30, none, 1, none⟩] 0 1 hc773 hc774 (by decide) hok773 hok774

def hc770 : HCert := HCert.splitP 5 29 hc771 hc772
theorem hok770 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨28, none, 1, none⟩, ⟨29, none, 1, none⟩] hc770 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨28, none, 1, none⟩, ⟨29, none, 1, none⟩] 5 29 hc771 hc772 (by decide) hok771 hok772

def hc769 : HCert := HCert.tight 4 hc770
theorem hok769 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨28, none, 1, none⟩, ⟨24, none, 1, none⟩] hc769 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨28, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 hc770 (by decide) hok770

def hc767 : HCert := HCert.splitP 4 27 hc768 hc769
theorem hok767 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨23, none, 1, none⟩, ⟨24, none, 1, none⟩] hc767 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨23, none, 1, none⟩, ⟨24, none, 1, none⟩] 4 27 hc768 hc769 (by decide) hok768 hok769

def hc766 : HCert := HCert.tight 4 hc767
theorem hok766 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨23, none, 1, none⟩, ⟨21, none, 1, none⟩] hc766 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨23, none, 1, none⟩, ⟨21, none, 1, none⟩] 4 hc767 (by decide) hok767

def hc765 : HCert := HCert.tight 3 hc766
theorem hok765 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc765 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 hc766 (by decide) hok766

def hc920 : HCert := HCert.tight 4 hc921
theorem hok920 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨96, (some 96), 1, none⟩, ⟨97, none, 1, none⟩, ⟨21, none, 1, none⟩] hc920 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨96, (some 96), 1, none⟩, ⟨97, none, 1, none⟩, ⟨21, none, 1, none⟩] 4 hc921 (by decide) hok921

def hc919 : HCert := HCert.tight 3 hc920
theorem hok919 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨96, (some 96), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc919 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨96, (some 96), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 hc920 (by decide) hok920

def hc926 : HCert := HCert.tight 4 hc927
theorem hok926 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨100, (some 100), 1, none⟩, ⟨101, none, 1, none⟩, ⟨21, none, 1, none⟩] hc926 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨100, (some 100), 1, none⟩, ⟨101, none, 1, none⟩, ⟨21, none, 1, none⟩] 4 hc927 (by decide) hok927

def hc925 : HCert := HCert.tight 3 hc926
theorem hok925 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨100, (some 100), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc925 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨100, (some 100), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 hc926 (by decide) hok926

def hc932 : HCert := HCert.tight 4 hc933
theorem hok932 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨102, (some 102), 1, none⟩, ⟨103, none, 1, none⟩, ⟨21, none, 1, none⟩] hc932 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨102, (some 102), 1, none⟩, ⟨103, none, 1, none⟩, ⟨21, none, 1, none⟩] 4 hc933 (by decide) hok933

def hc931 : HCert := HCert.tight 3 hc932
theorem hok931 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨102, (some 102), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc931 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨102, (some 102), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 hc932 (by decide) hok932

def hc938 : HCert := HCert.tight 4 hc939
theorem hok938 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨106, (some 106), 1, none⟩, ⟨107, none, 1, none⟩, ⟨21, none, 1, none⟩] hc938 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨106, (some 106), 1, none⟩, ⟨107, none, 1, none⟩, ⟨21, none, 1, none⟩] 4 hc939 (by decide) hok939

def hc937 : HCert := HCert.tight 3 hc938
theorem hok937 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨106, (some 106), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc937 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨106, (some 106), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 hc938 (by decide) hok938

def hc944 : HCert := HCert.tight 4 hc945
theorem hok944 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨108, (some 108), 1, none⟩, ⟨109, none, 1, none⟩, ⟨21, none, 1, none⟩] hc944 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨108, (some 108), 1, none⟩, ⟨109, none, 1, none⟩, ⟨21, none, 1, none⟩] 4 hc945 (by decide) hok945

def hc943 : HCert := HCert.tight 3 hc944
theorem hok943 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨108, (some 108), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc943 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨108, (some 108), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 hc944 (by decide) hok944

def hc950 : HCert := HCert.tight 4 hc951
theorem hok950 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨112, (some 112), 1, none⟩, ⟨113, none, 1, none⟩, ⟨21, none, 1, none⟩] hc950 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨112, (some 112), 1, none⟩, ⟨113, none, 1, none⟩, ⟨21, none, 1, none⟩] 4 hc951 (by decide) hok951

def hc949 : HCert := HCert.tight 3 hc950
theorem hok949 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨112, (some 112), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc949 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨112, (some 112), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 hc950 (by decide) hok950

def hc956 : HCert := HCert.tight 4 hc957
theorem hok956 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨126, (some 126), 1, none⟩, ⟨127, none, 1, none⟩, ⟨21, none, 1, none⟩] hc956 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨126, (some 126), 1, none⟩, ⟨127, none, 1, none⟩, ⟨21, none, 1, none⟩] 4 hc957 (by decide) hok957

def hc955 : HCert := HCert.tight 3 hc956
theorem hok955 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨126, (some 126), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc955 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨126, (some 126), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 hc956 (by decide) hok956

def hc962 : HCert := HCert.tight 4 hc963
theorem hok962 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨130, (some 130), 1, none⟩, ⟨131, none, 1, none⟩, ⟨21, none, 1, none⟩] hc962 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨130, (some 130), 1, none⟩, ⟨131, none, 1, none⟩, ⟨21, none, 1, none⟩] 4 hc963 (by decide) hok963

def hc961 : HCert := HCert.tight 3 hc962
theorem hok961 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨130, (some 130), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc961 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨130, (some 130), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 hc962 (by decide) hok962

def hc968 : HCert := HCert.tight 4 hc969
theorem hok968 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨137, none, 1, none⟩, ⟨21, none, 1, none⟩] hc968 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨137, none, 1, none⟩, ⟨21, none, 1, none⟩] 4 hc969 (by decide) hok969

def hc967 : HCert := HCert.tight 3 hc968
theorem hok967 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc967 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 hc968 (by decide) hok968

def hc974 : HCert := HCert.tight 4 hc975
theorem hok974 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨139, none, 1, none⟩, ⟨21, none, 1, none⟩] hc974 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨139, none, 1, none⟩, ⟨21, none, 1, none⟩] 4 hc975 (by decide) hok975

def hc973 : HCert := HCert.tight 3 hc974
theorem hok973 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc973 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 hc974 (by decide) hok974

def hc980 : HCert := HCert.tight 4 hc981
theorem hok980 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨148, (some 148), 1, none⟩, ⟨149, none, 1, none⟩, ⟨21, none, 1, none⟩] hc980 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨148, (some 148), 1, none⟩, ⟨149, none, 1, none⟩, ⟨21, none, 1, none⟩] 4 hc981 (by decide) hok981

def hc979 : HCert := HCert.tight 3 hc980
theorem hok979 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨148, (some 148), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc979 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨148, (some 148), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 hc980 (by decide) hok980

def hc986 : HCert := HCert.tight 4 hc987
theorem hok986 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨151, none, 1, none⟩, ⟨21, none, 1, none⟩] hc986 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨151, none, 1, none⟩, ⟨21, none, 1, none⟩] 4 hc987 (by decide) hok987

def hc985 : HCert := HCert.tight 3 hc986
theorem hok985 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc985 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 hc986 (by decide) hok986

def hc1084 : HCert := HCert.splitE 4 6 hc1085 hc1086
theorem hok1084 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨156, (some 156), 8, none⟩, ⟨250, (some 250), 6, none⟩, ⟨256, none, 1, none⟩] hc1084 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨156, (some 156), 8, none⟩, ⟨250, (some 250), 6, none⟩, ⟨256, none, 1, none⟩] 4 6 hc1085 hc1086 (by decide) hok1085 hok1086

def hc1082 : HCert := HCert.splitE 4 5 hc1083 hc1084
theorem hok1082 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨156, (some 156), 8, none⟩, ⟨250, (some 250), 5, none⟩, ⟨256, none, 1, none⟩] hc1082 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨156, (some 156), 8, none⟩, ⟨250, (some 250), 5, none⟩, ⟨256, none, 1, none⟩] 4 5 hc1083 hc1084 (by decide) hok1083 hok1084

def hc1080 : HCert := HCert.splitE 4 4 hc1081 hc1082
theorem hok1080 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨156, (some 156), 8, none⟩, ⟨250, (some 250), 4, none⟩, ⟨256, none, 1, none⟩] hc1080 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨156, (some 156), 8, none⟩, ⟨250, (some 250), 4, none⟩, ⟨256, none, 1, none⟩] 4 4 hc1081 hc1082 (by decide) hok1081 hok1082

def hc1078 : HCert := HCert.splitE 4 3 hc1079 hc1080
theorem hok1078 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨156, (some 156), 8, none⟩, ⟨250, (some 250), 3, none⟩, ⟨256, none, 1, none⟩] hc1078 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨156, (some 156), 8, none⟩, ⟨250, (some 250), 3, none⟩, ⟨256, none, 1, none⟩] 4 3 hc1079 hc1080 (by decide) hok1079 hok1080

def hc1076 : HCert := HCert.splitE 4 2 hc1077 hc1078
theorem hok1076 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨156, (some 156), 8, none⟩, ⟨250, (some 250), 2, none⟩, ⟨256, none, 1, none⟩] hc1076 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨156, (some 156), 8, none⟩, ⟨250, (some 250), 2, none⟩, ⟨256, none, 1, none⟩] 4 2 hc1077 hc1078 (by decide) hok1077 hok1078

def hc1074 : HCert := HCert.splitE 4 1 hc1075 hc1076
theorem hok1074 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨156, (some 156), 8, none⟩, ⟨250, (some 250), 1, none⟩, ⟨256, none, 1, none⟩] hc1074 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨156, (some 156), 8, none⟩, ⟨250, (some 250), 1, none⟩, ⟨256, none, 1, none⟩] 4 1 hc1075 hc1076 (by decide) hok1075 hok1076

def hc1073 : HCert := HCert.splitP 4 250 hc1074 hc1087
theorem hok1073 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨156, (some 156), 8, none⟩, ⟨250, (some 253), 1, none⟩, ⟨256, none, 1, none⟩] hc1073 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨156, (some 156), 8, none⟩, ⟨250, (some 253), 1, none⟩, ⟨256, none, 1, none⟩] 4 250 hc1074 hc1087 (by decide) hok1074 hok1087

def hc1072 : HCert := HCert.splitP 4 253 hc1073 hc1088
theorem hok1072 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨156, (some 156), 8, none⟩, ⟨250, (some 256), 1, none⟩, ⟨256, none, 1, none⟩] hc1072 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨156, (some 156), 8, none⟩, ⟨250, (some 256), 1, none⟩, ⟨256, none, 1, none⟩] 4 253 hc1073 hc1088 (by decide) hok1073 hok1088

def hc1070 : HCert := HCert.splitP 5 255 hc1071 hc1072
theorem hok1070 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨156, (some 156), 8, none⟩, ⟨250, (some 256), 1, none⟩, ⟨251, none, 1, none⟩] hc1070 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨156, (some 156), 8, none⟩, ⟨250, (some 256), 1, none⟩, ⟨251, none, 1, none⟩] 5 255 hc1071 hc1072 (by decide) hok1071 hok1072

def hc1069 : HCert := HCert.tight 4 hc1070
theorem hok1069 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨156, (some 156), 8, none⟩, ⟨250, (some 256), 1, none⟩, ⟨250, none, 1, none⟩] hc1069 = true :=
  @tight_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨156, (some 156), 8, none⟩, ⟨250, (some 256), 1, none⟩, ⟨250, none, 1, none⟩] 4 hc1070 (by decide) hok1070

def hc1067 : HCert := HCert.splitP 4 249 hc1068 hc1069
theorem hok1067 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨156, (some 156), 8, none⟩, ⟨249, (some 256), 1, none⟩, ⟨250, none, 1, none⟩] hc1067 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨156, (some 156), 8, none⟩, ⟨249, (some 256), 1, none⟩, ⟨250, none, 1, none⟩] 4 249 hc1068 hc1069 (by decide) hok1068 hok1069

def hc1065 : HCert := HCert.splitP 4 248 hc1066 hc1067
theorem hok1065 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨156, (some 156), 8, none⟩, ⟨240, (some 256), 1, none⟩, ⟨250, none, 1, none⟩] hc1065 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨156, (some 156), 8, none⟩, ⟨240, (some 256), 1, none⟩, ⟨250, none, 1, none⟩] 4 248 hc1066 hc1067 (by decide) hok1066 hok1067

def hc1064 : HCert := HCert.splitP 4 256 hc1065 hc1089
theorem hok1064 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨156, (some 156), 8, none⟩, ⟨240, (some 258), 1, none⟩, ⟨250, none, 1, none⟩] hc1064 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨156, (some 156), 8, none⟩, ⟨240, (some 258), 1, none⟩, ⟨250, none, 1, none⟩] 4 256 hc1065 hc1089 (by decide) hok1065 hok1089

def hc1063 : HCert := HCert.splitP 4 258 hc1064 hc1090
theorem hok1063 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨156, (some 156), 8, none⟩, ⟨240, (some 276), 1, none⟩, ⟨250, none, 1, none⟩] hc1063 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨156, (some 156), 8, none⟩, ⟨240, (some 276), 1, none⟩, ⟨250, none, 1, none⟩] 4 258 hc1064 hc1090 (by decide) hok1064 hok1090

def hc1062 : HCert := HCert.splitP 4 276 hc1063 hc1091
theorem hok1062 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨156, (some 156), 8, none⟩, ⟨240, (some 278), 1, none⟩, ⟨250, none, 1, none⟩] hc1062 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨156, (some 156), 8, none⟩, ⟨240, (some 278), 1, none⟩, ⟨250, none, 1, none⟩] 4 276 hc1063 hc1091 (by decide) hok1063 hok1091

def hc1061 : HCert := HCert.splitP 4 278 hc1062 hc1092
theorem hok1061 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨156, (some 156), 8, none⟩, ⟨240, (some 316), 1, none⟩, ⟨250, none, 1, none⟩] hc1061 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨156, (some 156), 8, none⟩, ⟨240, (some 316), 1, none⟩, ⟨250, none, 1, none⟩] 4 278 hc1062 hc1092 (by decide) hok1062 hok1092

def hc1059 : HCert := HCert.splitP 5 249 hc1060 hc1061
theorem hok1059 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨156, (some 156), 8, none⟩, ⟨240, (some 316), 1, none⟩, ⟨241, none, 1, none⟩] hc1059 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨156, (some 156), 8, none⟩, ⟨240, (some 316), 1, none⟩, ⟨241, none, 1, none⟩] 5 249 hc1060 hc1061 (by decide) hok1060 hok1061

def hc1058 : HCert := HCert.tight 4 hc1059
theorem hok1058 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨156, (some 156), 8, none⟩, ⟨240, (some 316), 1, none⟩, ⟨166, none, 1, none⟩] hc1058 = true :=
  @tight_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨156, (some 156), 8, none⟩, ⟨240, (some 316), 1, none⟩, ⟨166, none, 1, none⟩] 4 hc1059 (by decide) hok1059

def hc1056 : HCert := HCert.splitP 4 239 hc1057 hc1058
theorem hok1056 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨156, (some 156), 8, none⟩, ⟨162, (some 316), 1, none⟩, ⟨166, none, 1, none⟩] hc1056 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨156, (some 156), 8, none⟩, ⟨162, (some 316), 1, none⟩, ⟨166, none, 1, none⟩] 4 239 hc1057 hc1058 (by decide) hok1057 hok1058

def hc1055 : HCert := HCert.splitP 4 316 hc1056 hc1093
theorem hok1055 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨156, (some 156), 8, none⟩, ⟨162, (some 325), 1, none⟩, ⟨166, none, 1, none⟩] hc1055 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨156, (some 156), 8, none⟩, ⟨162, (some 325), 1, none⟩, ⟨166, none, 1, none⟩] 4 316 hc1056 hc1093 (by decide) hok1056 hok1093

def hc1054 : HCert := HCert.splitP 4 325 hc1055 hc1094
theorem hok1054 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨156, (some 156), 8, none⟩, ⟨162, none, 1, none⟩, ⟨166, none, 1, none⟩] hc1054 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨156, (some 156), 8, none⟩, ⟨162, none, 1, none⟩, ⟨166, none, 1, none⟩] 4 325 hc1055 hc1094 (by decide) hok1055 hok1094

def hc1052 : HCert := HCert.splitE 3 7 hc1053 hc1054
theorem hok1052 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨156, (some 156), 7, none⟩, ⟨162, none, 1, none⟩, ⟨166, none, 1, none⟩] hc1052 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨156, (some 156), 7, none⟩, ⟨162, none, 1, none⟩, ⟨166, none, 1, none⟩] 3 7 hc1053 hc1054 (by decide) hok1053 hok1054

def hc1050 : HCert := HCert.splitE 3 6 hc1051 hc1052
theorem hok1050 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨156, (some 156), 6, none⟩, ⟨162, none, 1, none⟩, ⟨166, none, 1, none⟩] hc1050 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨156, (some 156), 6, none⟩, ⟨162, none, 1, none⟩, ⟨166, none, 1, none⟩] 3 6 hc1051 hc1052 (by decide) hok1051 hok1052

def hc1048 : HCert := HCert.splitE 2 7 hc1049 hc1050
theorem hok1048 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 7, none⟩, ⟨156, (some 156), 6, none⟩, ⟨162, none, 1, none⟩, ⟨166, none, 1, none⟩] hc1048 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 7, none⟩, ⟨156, (some 156), 6, none⟩, ⟨162, none, 1, none⟩, ⟨166, none, 1, none⟩] 2 7 hc1049 hc1050 (by decide) hok1049 hok1050

def hc1046 : HCert := HCert.splitE 2 6 hc1047 hc1048
theorem hok1046 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 6, none⟩, ⟨156, (some 156), 6, none⟩, ⟨162, none, 1, none⟩, ⟨166, none, 1, none⟩] hc1046 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 6, none⟩, ⟨156, (some 156), 6, none⟩, ⟨162, none, 1, none⟩, ⟨166, none, 1, none⟩] 2 6 hc1047 hc1048 (by decide) hok1047 hok1048

def hc1044 : HCert := HCert.splitE 1 7 hc1045 hc1046
theorem hok1044 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 7, none⟩, ⟨18, (some 18), 6, none⟩, ⟨156, (some 156), 6, none⟩, ⟨162, none, 1, none⟩, ⟨166, none, 1, none⟩] hc1044 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 7, none⟩, ⟨18, (some 18), 6, none⟩, ⟨156, (some 156), 6, none⟩, ⟨162, none, 1, none⟩, ⟨166, none, 1, none⟩] 1 7 hc1045 hc1046 (by decide) hok1045 hok1046

def hc1042 : HCert := HCert.splitE 1 6 hc1043 hc1044
theorem hok1042 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨156, (some 156), 6, none⟩, ⟨162, none, 1, none⟩, ⟨166, none, 1, none⟩] hc1042 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨156, (some 156), 6, none⟩, ⟨162, none, 1, none⟩, ⟨166, none, 1, none⟩] 1 6 hc1043 hc1044 (by decide) hok1043 hok1044

def hc1040 : HCert := HCert.splitE 0 7 hc1041 hc1042
theorem hok1040 : checkH holes [⟨2, (some 2), 7, none⟩, ⟨4, (some 4), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨156, (some 156), 6, none⟩, ⟨162, none, 1, none⟩, ⟨166, none, 1, none⟩] hc1040 = true :=
  @splitE_okH holes [⟨2, (some 2), 7, none⟩, ⟨4, (some 4), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨156, (some 156), 6, none⟩, ⟨162, none, 1, none⟩, ⟨166, none, 1, none⟩] 0 7 hc1041 hc1042 (by decide) hok1041 hok1042

def hc1038 : HCert := HCert.splitE 0 6 hc1039 hc1040
theorem hok1038 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨156, (some 156), 6, none⟩, ⟨162, none, 1, none⟩, ⟨166, none, 1, none⟩] hc1038 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨156, (some 156), 6, none⟩, ⟨162, none, 1, none⟩, ⟨166, none, 1, none⟩] 0 6 hc1039 hc1040 (by decide) hok1039 hok1040

def hc1036 : HCert := HCert.splitE 3 5 hc1037 hc1038
theorem hok1036 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨156, (some 156), 5, none⟩, ⟨162, none, 1, none⟩, ⟨166, none, 1, none⟩] hc1036 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨156, (some 156), 5, none⟩, ⟨162, none, 1, none⟩, ⟨166, none, 1, none⟩] 3 5 hc1037 hc1038 (by decide) hok1037 hok1038

def hc1034 : HCert := HCert.splitE 1 5 hc1035 hc1036
theorem hok1034 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨156, (some 156), 5, none⟩, ⟨162, none, 1, none⟩, ⟨166, none, 1, none⟩] hc1034 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨156, (some 156), 5, none⟩, ⟨162, none, 1, none⟩, ⟨166, none, 1, none⟩] 1 5 hc1035 hc1036 (by decide) hok1035 hok1036

def hc1032 : HCert := HCert.splitE 3 4 hc1033 hc1034
theorem hok1032 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨156, (some 156), 4, none⟩, ⟨162, none, 1, none⟩, ⟨166, none, 1, none⟩] hc1032 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨156, (some 156), 4, none⟩, ⟨162, none, 1, none⟩, ⟨166, none, 1, none⟩] 3 4 hc1033 hc1034 (by decide) hok1033 hok1034

def hc1030 : HCert := HCert.splitE 2 5 hc1031 hc1032
theorem hok1030 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 5, none⟩, ⟨156, (some 156), 4, none⟩, ⟨162, none, 1, none⟩, ⟨166, none, 1, none⟩] hc1030 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 5, none⟩, ⟨156, (some 156), 4, none⟩, ⟨162, none, 1, none⟩, ⟨166, none, 1, none⟩] 2 5 hc1031 hc1032 (by decide) hok1031 hok1032

def hc1028 : HCert := HCert.splitE 2 4 hc1029 hc1030
theorem hok1028 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 4, none⟩, ⟨156, (some 156), 4, none⟩, ⟨162, none, 1, none⟩, ⟨166, none, 1, none⟩] hc1028 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 4, none⟩, ⟨156, (some 156), 4, none⟩, ⟨162, none, 1, none⟩, ⟨166, none, 1, none⟩] 2 4 hc1029 hc1030 (by decide) hok1029 hok1030

def hc1026 : HCert := HCert.splitE 1 4 hc1027 hc1028
theorem hok1026 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨156, (some 156), 4, none⟩, ⟨162, none, 1, none⟩, ⟨166, none, 1, none⟩] hc1026 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨156, (some 156), 4, none⟩, ⟨162, none, 1, none⟩, ⟨166, none, 1, none⟩] 1 4 hc1027 hc1028 (by decide) hok1027 hok1028

def hc1024 : HCert := HCert.splitE 0 5 hc1025 hc1026
theorem hok1024 : checkH holes [⟨2, (some 2), 5, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨156, (some 156), 4, none⟩, ⟨162, none, 1, none⟩, ⟨166, none, 1, none⟩] hc1024 = true :=
  @splitE_okH holes [⟨2, (some 2), 5, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨156, (some 156), 4, none⟩, ⟨162, none, 1, none⟩, ⟨166, none, 1, none⟩] 0 5 hc1025 hc1026 (by decide) hok1025 hok1026

def hc1022 : HCert := HCert.splitE 0 4 hc1023 hc1024
theorem hok1022 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨156, (some 156), 4, none⟩, ⟨162, none, 1, none⟩, ⟨166, none, 1, none⟩] hc1022 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨156, (some 156), 4, none⟩, ⟨162, none, 1, none⟩, ⟨166, none, 1, none⟩] 0 4 hc1023 hc1024 (by decide) hok1023 hok1024

def hc1020 : HCert := HCert.splitE 3 3 hc1021 hc1022
theorem hok1020 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨156, (some 156), 3, none⟩, ⟨162, none, 1, none⟩, ⟨166, none, 1, none⟩] hc1020 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨156, (some 156), 3, none⟩, ⟨162, none, 1, none⟩, ⟨166, none, 1, none⟩] 3 3 hc1021 hc1022 (by decide) hok1021 hok1022

def hc1018 : HCert := HCert.splitE 3 2 hc1019 hc1020
theorem hok1018 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨156, (some 156), 2, none⟩, ⟨162, none, 1, none⟩, ⟨166, none, 1, none⟩] hc1018 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨156, (some 156), 2, none⟩, ⟨162, none, 1, none⟩, ⟨166, none, 1, none⟩] 3 2 hc1019 hc1020 (by decide) hok1019 hok1020

def hc1016 : HCert := HCert.splitE 2 3 hc1017 hc1018
theorem hok1016 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 3, none⟩, ⟨156, (some 156), 2, none⟩, ⟨162, none, 1, none⟩, ⟨166, none, 1, none⟩] hc1016 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 3, none⟩, ⟨156, (some 156), 2, none⟩, ⟨162, none, 1, none⟩, ⟨166, none, 1, none⟩] 2 3 hc1017 hc1018 (by decide) hok1017 hok1018

def hc1014 : HCert := HCert.splitE 2 2 hc1015 hc1016
theorem hok1014 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 2, none⟩, ⟨156, (some 156), 2, none⟩, ⟨162, none, 1, none⟩, ⟨166, none, 1, none⟩] hc1014 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 2, none⟩, ⟨156, (some 156), 2, none⟩, ⟨162, none, 1, none⟩, ⟨166, none, 1, none⟩] 2 2 hc1015 hc1016 (by decide) hok1015 hok1016

def hc1012 : HCert := HCert.splitE 1 3 hc1013 hc1014
theorem hok1012 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 3, none⟩, ⟨18, (some 18), 2, none⟩, ⟨156, (some 156), 2, none⟩, ⟨162, none, 1, none⟩, ⟨166, none, 1, none⟩] hc1012 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 3, none⟩, ⟨18, (some 18), 2, none⟩, ⟨156, (some 156), 2, none⟩, ⟨162, none, 1, none⟩, ⟨166, none, 1, none⟩] 1 3 hc1013 hc1014 (by decide) hok1013 hok1014

def hc1010 : HCert := HCert.splitE 1 2 hc1011 hc1012
theorem hok1010 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨156, (some 156), 2, none⟩, ⟨162, none, 1, none⟩, ⟨166, none, 1, none⟩] hc1010 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨156, (some 156), 2, none⟩, ⟨162, none, 1, none⟩, ⟨166, none, 1, none⟩] 1 2 hc1011 hc1012 (by decide) hok1011 hok1012

def hc1008 : HCert := HCert.splitE 0 3 hc1009 hc1010
theorem hok1008 : checkH holes [⟨2, (some 2), 3, none⟩, ⟨4, (some 4), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨156, (some 156), 2, none⟩, ⟨162, none, 1, none⟩, ⟨166, none, 1, none⟩] hc1008 = true :=
  @splitE_okH holes [⟨2, (some 2), 3, none⟩, ⟨4, (some 4), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨156, (some 156), 2, none⟩, ⟨162, none, 1, none⟩, ⟨166, none, 1, none⟩] 0 3 hc1009 hc1010 (by decide) hok1009 hok1010

def hc1006 : HCert := HCert.splitE 0 2 hc1007 hc1008
theorem hok1006 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨156, (some 156), 2, none⟩, ⟨162, none, 1, none⟩, ⟨166, none, 1, none⟩] hc1006 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨156, (some 156), 2, none⟩, ⟨162, none, 1, none⟩, ⟨166, none, 1, none⟩] 0 2 hc1007 hc1008 (by decide) hok1007 hok1008

def hc1004 : HCert := HCert.splitE 3 1 hc1005 hc1006
theorem hok1004 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨156, (some 156), 1, none⟩, ⟨162, none, 1, none⟩, ⟨166, none, 1, none⟩] hc1004 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨156, (some 156), 1, none⟩, ⟨162, none, 1, none⟩, ⟨166, none, 1, none⟩] 3 1 hc1005 hc1006 (by decide) hok1005 hok1006

def hc1002 : HCert := HCert.splitE 1 1 hc1003 hc1004
theorem hok1002 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 2, none⟩, ⟨156, (some 156), 1, none⟩, ⟨162, none, 1, none⟩, ⟨166, none, 1, none⟩] hc1002 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 2, none⟩, ⟨156, (some 156), 1, none⟩, ⟨162, none, 1, none⟩, ⟨166, none, 1, none⟩] 1 1 hc1003 hc1004 (by decide) hok1003 hok1004

def hc1000 : HCert := HCert.splitE 2 1 hc1001 hc1002
theorem hok1000 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨156, (some 156), 1, none⟩, ⟨162, none, 1, none⟩, ⟨166, none, 1, none⟩] hc1000 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨156, (some 156), 1, none⟩, ⟨162, none, 1, none⟩, ⟨166, none, 1, none⟩] 2 1 hc1001 hc1002 (by decide) hok1001 hok1002

def hc998 : HCert := HCert.splitE 0 1 hc999 hc1000
theorem hok998 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨156, (some 156), 1, none⟩, ⟨162, none, 1, none⟩, ⟨166, none, 1, none⟩] hc998 = true :=
  @splitE_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨156, (some 156), 1, none⟩, ⟨162, none, 1, none⟩, ⟨166, none, 1, none⟩] 0 1 hc999 hc1000 (by decide) hok999 hok1000

def hc996 : HCert := HCert.splitP 5 165 hc997 hc998
theorem hok996 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨156, (some 156), 1, none⟩, ⟨162, none, 1, none⟩, ⟨163, none, 1, none⟩] hc996 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨156, (some 156), 1, none⟩, ⟨162, none, 1, none⟩, ⟨163, none, 1, none⟩] 5 165 hc997 hc998 (by decide) hok997 hok998

def hc995 : HCert := HCert.tight 4 hc996
theorem hok995 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨156, (some 156), 1, none⟩, ⟨162, none, 1, none⟩, ⟨158, none, 1, none⟩] hc995 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨156, (some 156), 1, none⟩, ⟨162, none, 1, none⟩, ⟨158, none, 1, none⟩] 4 hc996 (by decide) hok996

def hc993 : HCert := HCert.splitP 4 161 hc994 hc995
theorem hok993 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨156, (some 156), 1, none⟩, ⟨157, none, 1, none⟩, ⟨158, none, 1, none⟩] hc993 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨156, (some 156), 1, none⟩, ⟨157, none, 1, none⟩, ⟨158, none, 1, none⟩] 4 161 hc994 hc995 (by decide) hok994 hok995

def hc992 : HCert := HCert.tight 4 hc993
theorem hok992 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨156, (some 156), 1, none⟩, ⟨157, none, 1, none⟩, ⟨21, none, 1, none⟩] hc992 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨156, (some 156), 1, none⟩, ⟨157, none, 1, none⟩, ⟨21, none, 1, none⟩] 4 hc993 (by decide) hok993

def hc991 : HCert := HCert.tight 3 hc992
theorem hok991 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨156, (some 156), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc991 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨156, (some 156), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 hc992 (by decide) hok992

def hc1099 : HCert := HCert.tight 4 hc1100
theorem hok1099 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨163, none, 1, none⟩, ⟨21, none, 1, none⟩] hc1099 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨163, none, 1, none⟩, ⟨21, none, 1, none⟩] 4 hc1100 (by decide) hok1100

def hc1098 : HCert := HCert.tight 3 hc1099
theorem hok1098 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc1098 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 hc1099 (by decide) hok1099

def hc1105 : HCert := HCert.tight 4 hc1106
theorem hok1105 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨167, none, 1, none⟩, ⟨21, none, 1, none⟩] hc1105 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨167, none, 1, none⟩, ⟨21, none, 1, none⟩] 4 hc1106 (by decide) hok1106

def hc1104 : HCert := HCert.tight 3 hc1105
theorem hok1104 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc1104 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 hc1105 (by decide) hok1105

def hc1169 : HCert := HCert.splitE 3 6 hc1170 hc1171
theorem hok1169 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨172, (some 172), 6, none⟩, ⟨178, none, 1, none⟩, ⟨180, none, 1, none⟩] hc1169 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨172, (some 172), 6, none⟩, ⟨178, none, 1, none⟩, ⟨180, none, 1, none⟩] 3 6 hc1170 hc1171 (by decide) hok1170 hok1171

def hc1167 : HCert := HCert.splitE 2 7 hc1168 hc1169
theorem hok1167 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 7, none⟩, ⟨172, (some 172), 6, none⟩, ⟨178, none, 1, none⟩, ⟨180, none, 1, none⟩] hc1167 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 7, none⟩, ⟨172, (some 172), 6, none⟩, ⟨178, none, 1, none⟩, ⟨180, none, 1, none⟩] 2 7 hc1168 hc1169 (by decide) hok1168 hok1169

def hc1165 : HCert := HCert.splitE 2 6 hc1166 hc1167
theorem hok1165 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 6, none⟩, ⟨172, (some 172), 6, none⟩, ⟨178, none, 1, none⟩, ⟨180, none, 1, none⟩] hc1165 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 6, none⟩, ⟨172, (some 172), 6, none⟩, ⟨178, none, 1, none⟩, ⟨180, none, 1, none⟩] 2 6 hc1166 hc1167 (by decide) hok1166 hok1167

def hc1163 : HCert := HCert.splitE 1 7 hc1164 hc1165
theorem hok1163 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 7, none⟩, ⟨18, (some 18), 6, none⟩, ⟨172, (some 172), 6, none⟩, ⟨178, none, 1, none⟩, ⟨180, none, 1, none⟩] hc1163 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 7, none⟩, ⟨18, (some 18), 6, none⟩, ⟨172, (some 172), 6, none⟩, ⟨178, none, 1, none⟩, ⟨180, none, 1, none⟩] 1 7 hc1164 hc1165 (by decide) hok1164 hok1165

def hc1161 : HCert := HCert.splitE 1 6 hc1162 hc1163
theorem hok1161 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨172, (some 172), 6, none⟩, ⟨178, none, 1, none⟩, ⟨180, none, 1, none⟩] hc1161 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨172, (some 172), 6, none⟩, ⟨178, none, 1, none⟩, ⟨180, none, 1, none⟩] 1 6 hc1162 hc1163 (by decide) hok1162 hok1163

def hc1159 : HCert := HCert.splitE 0 7 hc1160 hc1161
theorem hok1159 : checkH holes [⟨2, (some 2), 7, none⟩, ⟨4, (some 4), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨172, (some 172), 6, none⟩, ⟨178, none, 1, none⟩, ⟨180, none, 1, none⟩] hc1159 = true :=
  @splitE_okH holes [⟨2, (some 2), 7, none⟩, ⟨4, (some 4), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨172, (some 172), 6, none⟩, ⟨178, none, 1, none⟩, ⟨180, none, 1, none⟩] 0 7 hc1160 hc1161 (by decide) hok1160 hok1161

def hc1157 : HCert := HCert.splitE 0 6 hc1158 hc1159
theorem hok1157 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨172, (some 172), 6, none⟩, ⟨178, none, 1, none⟩, ⟨180, none, 1, none⟩] hc1157 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨172, (some 172), 6, none⟩, ⟨178, none, 1, none⟩, ⟨180, none, 1, none⟩] 0 6 hc1158 hc1159 (by decide) hok1158 hok1159

def hc1155 : HCert := HCert.splitE 3 5 hc1156 hc1157
theorem hok1155 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨172, (some 172), 5, none⟩, ⟨178, none, 1, none⟩, ⟨180, none, 1, none⟩] hc1155 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨172, (some 172), 5, none⟩, ⟨178, none, 1, none⟩, ⟨180, none, 1, none⟩] 3 5 hc1156 hc1157 (by decide) hok1156 hok1157

def hc1153 : HCert := HCert.splitE 1 5 hc1154 hc1155
theorem hok1153 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨172, (some 172), 5, none⟩, ⟨178, none, 1, none⟩, ⟨180, none, 1, none⟩] hc1153 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨172, (some 172), 5, none⟩, ⟨178, none, 1, none⟩, ⟨180, none, 1, none⟩] 1 5 hc1154 hc1155 (by decide) hok1154 hok1155

def hc1151 : HCert := HCert.splitE 3 4 hc1152 hc1153
theorem hok1151 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨172, (some 172), 4, none⟩, ⟨178, none, 1, none⟩, ⟨180, none, 1, none⟩] hc1151 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨172, (some 172), 4, none⟩, ⟨178, none, 1, none⟩, ⟨180, none, 1, none⟩] 3 4 hc1152 hc1153 (by decide) hok1152 hok1153

def hc1149 : HCert := HCert.splitE 2 5 hc1150 hc1151
theorem hok1149 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 5, none⟩, ⟨172, (some 172), 4, none⟩, ⟨178, none, 1, none⟩, ⟨180, none, 1, none⟩] hc1149 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 5, none⟩, ⟨172, (some 172), 4, none⟩, ⟨178, none, 1, none⟩, ⟨180, none, 1, none⟩] 2 5 hc1150 hc1151 (by decide) hok1150 hok1151

def hc1147 : HCert := HCert.splitE 2 4 hc1148 hc1149
theorem hok1147 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 4, none⟩, ⟨172, (some 172), 4, none⟩, ⟨178, none, 1, none⟩, ⟨180, none, 1, none⟩] hc1147 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 4, none⟩, ⟨172, (some 172), 4, none⟩, ⟨178, none, 1, none⟩, ⟨180, none, 1, none⟩] 2 4 hc1148 hc1149 (by decide) hok1148 hok1149

def hc1145 : HCert := HCert.splitE 1 4 hc1146 hc1147
theorem hok1145 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨172, (some 172), 4, none⟩, ⟨178, none, 1, none⟩, ⟨180, none, 1, none⟩] hc1145 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨172, (some 172), 4, none⟩, ⟨178, none, 1, none⟩, ⟨180, none, 1, none⟩] 1 4 hc1146 hc1147 (by decide) hok1146 hok1147

def hc1143 : HCert := HCert.splitE 0 5 hc1144 hc1145
theorem hok1143 : checkH holes [⟨2, (some 2), 5, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨172, (some 172), 4, none⟩, ⟨178, none, 1, none⟩, ⟨180, none, 1, none⟩] hc1143 = true :=
  @splitE_okH holes [⟨2, (some 2), 5, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨172, (some 172), 4, none⟩, ⟨178, none, 1, none⟩, ⟨180, none, 1, none⟩] 0 5 hc1144 hc1145 (by decide) hok1144 hok1145

def hc1141 : HCert := HCert.splitE 0 4 hc1142 hc1143
theorem hok1141 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨172, (some 172), 4, none⟩, ⟨178, none, 1, none⟩, ⟨180, none, 1, none⟩] hc1141 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨172, (some 172), 4, none⟩, ⟨178, none, 1, none⟩, ⟨180, none, 1, none⟩] 0 4 hc1142 hc1143 (by decide) hok1142 hok1143

def hc1139 : HCert := HCert.splitE 3 3 hc1140 hc1141
theorem hok1139 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨172, (some 172), 3, none⟩, ⟨178, none, 1, none⟩, ⟨180, none, 1, none⟩] hc1139 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨172, (some 172), 3, none⟩, ⟨178, none, 1, none⟩, ⟨180, none, 1, none⟩] 3 3 hc1140 hc1141 (by decide) hok1140 hok1141

def hc1137 : HCert := HCert.splitE 3 2 hc1138 hc1139
theorem hok1137 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨172, (some 172), 2, none⟩, ⟨178, none, 1, none⟩, ⟨180, none, 1, none⟩] hc1137 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨172, (some 172), 2, none⟩, ⟨178, none, 1, none⟩, ⟨180, none, 1, none⟩] 3 2 hc1138 hc1139 (by decide) hok1138 hok1139

def hc1135 : HCert := HCert.splitE 2 3 hc1136 hc1137
theorem hok1135 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 3, none⟩, ⟨172, (some 172), 2, none⟩, ⟨178, none, 1, none⟩, ⟨180, none, 1, none⟩] hc1135 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 3, none⟩, ⟨172, (some 172), 2, none⟩, ⟨178, none, 1, none⟩, ⟨180, none, 1, none⟩] 2 3 hc1136 hc1137 (by decide) hok1136 hok1137

def hc1133 : HCert := HCert.splitE 2 2 hc1134 hc1135
theorem hok1133 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 2, none⟩, ⟨172, (some 172), 2, none⟩, ⟨178, none, 1, none⟩, ⟨180, none, 1, none⟩] hc1133 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 2, none⟩, ⟨172, (some 172), 2, none⟩, ⟨178, none, 1, none⟩, ⟨180, none, 1, none⟩] 2 2 hc1134 hc1135 (by decide) hok1134 hok1135

def hc1131 : HCert := HCert.splitE 1 3 hc1132 hc1133
theorem hok1131 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 3, none⟩, ⟨18, (some 18), 2, none⟩, ⟨172, (some 172), 2, none⟩, ⟨178, none, 1, none⟩, ⟨180, none, 1, none⟩] hc1131 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 3, none⟩, ⟨18, (some 18), 2, none⟩, ⟨172, (some 172), 2, none⟩, ⟨178, none, 1, none⟩, ⟨180, none, 1, none⟩] 1 3 hc1132 hc1133 (by decide) hok1132 hok1133

def hc1129 : HCert := HCert.splitE 1 2 hc1130 hc1131
theorem hok1129 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨172, (some 172), 2, none⟩, ⟨178, none, 1, none⟩, ⟨180, none, 1, none⟩] hc1129 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨172, (some 172), 2, none⟩, ⟨178, none, 1, none⟩, ⟨180, none, 1, none⟩] 1 2 hc1130 hc1131 (by decide) hok1130 hok1131

def hc1127 : HCert := HCert.splitE 0 3 hc1128 hc1129
theorem hok1127 : checkH holes [⟨2, (some 2), 3, none⟩, ⟨4, (some 4), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨172, (some 172), 2, none⟩, ⟨178, none, 1, none⟩, ⟨180, none, 1, none⟩] hc1127 = true :=
  @splitE_okH holes [⟨2, (some 2), 3, none⟩, ⟨4, (some 4), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨172, (some 172), 2, none⟩, ⟨178, none, 1, none⟩, ⟨180, none, 1, none⟩] 0 3 hc1128 hc1129 (by decide) hok1128 hok1129

def hc1125 : HCert := HCert.splitE 0 2 hc1126 hc1127
theorem hok1125 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨172, (some 172), 2, none⟩, ⟨178, none, 1, none⟩, ⟨180, none, 1, none⟩] hc1125 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨172, (some 172), 2, none⟩, ⟨178, none, 1, none⟩, ⟨180, none, 1, none⟩] 0 2 hc1126 hc1127 (by decide) hok1126 hok1127

def hc1123 : HCert := HCert.splitE 3 1 hc1124 hc1125
theorem hok1123 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨172, (some 172), 1, none⟩, ⟨178, none, 1, none⟩, ⟨180, none, 1, none⟩] hc1123 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨172, (some 172), 1, none⟩, ⟨178, none, 1, none⟩, ⟨180, none, 1, none⟩] 3 1 hc1124 hc1125 (by decide) hok1124 hok1125

def hc1121 : HCert := HCert.splitE 1 1 hc1122 hc1123
theorem hok1121 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 2, none⟩, ⟨172, (some 172), 1, none⟩, ⟨178, none, 1, none⟩, ⟨180, none, 1, none⟩] hc1121 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 2, none⟩, ⟨172, (some 172), 1, none⟩, ⟨178, none, 1, none⟩, ⟨180, none, 1, none⟩] 1 1 hc1122 hc1123 (by decide) hok1122 hok1123

def hc1119 : HCert := HCert.splitE 2 1 hc1120 hc1121
theorem hok1119 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨178, none, 1, none⟩, ⟨180, none, 1, none⟩] hc1119 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨178, none, 1, none⟩, ⟨180, none, 1, none⟩] 2 1 hc1120 hc1121 (by decide) hok1120 hok1121

def hc1117 : HCert := HCert.splitE 0 1 hc1118 hc1119
theorem hok1117 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨178, none, 1, none⟩, ⟨180, none, 1, none⟩] hc1117 = true :=
  @splitE_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨178, none, 1, none⟩, ⟨180, none, 1, none⟩] 0 1 hc1118 hc1119 (by decide) hok1118 hok1119

def hc1115 : HCert := HCert.splitP 5 179 hc1116 hc1117
theorem hok1115 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨178, none, 1, none⟩, ⟨179, none, 1, none⟩] hc1115 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨178, none, 1, none⟩, ⟨179, none, 1, none⟩] 5 179 hc1116 hc1117 (by decide) hok1116 hok1117

def hc1114 : HCert := HCert.tight 4 hc1115
theorem hok1114 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨178, none, 1, none⟩, ⟨174, none, 1, none⟩] hc1114 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨178, none, 1, none⟩, ⟨174, none, 1, none⟩] 4 hc1115 (by decide) hok1115

def hc1112 : HCert := HCert.splitP 4 177 hc1113 hc1114
theorem hok1112 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨173, none, 1, none⟩, ⟨174, none, 1, none⟩] hc1112 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨173, none, 1, none⟩, ⟨174, none, 1, none⟩] 4 177 hc1113 hc1114 (by decide) hok1113 hok1114

def hc1111 : HCert := HCert.tight 4 hc1112
theorem hok1111 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨173, none, 1, none⟩, ⟨21, none, 1, none⟩] hc1111 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨173, none, 1, none⟩, ⟨21, none, 1, none⟩] 4 hc1112 (by decide) hok1112

def hc1110 : HCert := HCert.tight 3 hc1111
theorem hok1110 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc1110 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 hc1111 (by decide) hok1111

def hc1184 : HCert := HCert.tight 4 hc1185
theorem hok1184 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨191, none, 1, none⟩, ⟨21, none, 1, none⟩] hc1184 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨191, none, 1, none⟩, ⟨21, none, 1, none⟩] 4 hc1185 (by decide) hok1185

def hc1183 : HCert := HCert.tight 3 hc1184
theorem hok1183 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc1183 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 hc1184 (by decide) hok1184

def hc1230 : HCert := HCert.splitE 3 4 hc1231 hc1232
theorem hok1230 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨192, (some 192), 4, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] hc1230 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨192, (some 192), 4, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] 3 4 hc1231 hc1232 (by decide) hok1231 hok1232

def hc1228 : HCert := HCert.splitE 2 5 hc1229 hc1230
theorem hok1228 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 5, none⟩, ⟨192, (some 192), 4, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] hc1228 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 5, none⟩, ⟨192, (some 192), 4, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] 2 5 hc1229 hc1230 (by decide) hok1229 hok1230

def hc1226 : HCert := HCert.splitE 2 4 hc1227 hc1228
theorem hok1226 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 4, none⟩, ⟨192, (some 192), 4, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] hc1226 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 4, none⟩, ⟨192, (some 192), 4, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] 2 4 hc1227 hc1228 (by decide) hok1227 hok1228

def hc1224 : HCert := HCert.splitE 1 4 hc1225 hc1226
theorem hok1224 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨192, (some 192), 4, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] hc1224 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨192, (some 192), 4, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] 1 4 hc1225 hc1226 (by decide) hok1225 hok1226

def hc1222 : HCert := HCert.splitE 0 5 hc1223 hc1224
theorem hok1222 : checkH holes [⟨2, (some 2), 5, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨192, (some 192), 4, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] hc1222 = true :=
  @splitE_okH holes [⟨2, (some 2), 5, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨192, (some 192), 4, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] 0 5 hc1223 hc1224 (by decide) hok1223 hok1224

def hc1220 : HCert := HCert.splitE 0 4 hc1221 hc1222
theorem hok1220 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨192, (some 192), 4, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] hc1220 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨192, (some 192), 4, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] 0 4 hc1221 hc1222 (by decide) hok1221 hok1222

def hc1218 : HCert := HCert.splitE 3 3 hc1219 hc1220
theorem hok1218 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨192, (some 192), 3, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] hc1218 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨192, (some 192), 3, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] 3 3 hc1219 hc1220 (by decide) hok1219 hok1220

def hc1216 : HCert := HCert.splitE 3 2 hc1217 hc1218
theorem hok1216 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨192, (some 192), 2, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] hc1216 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨192, (some 192), 2, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] 3 2 hc1217 hc1218 (by decide) hok1217 hok1218

def hc1214 : HCert := HCert.splitE 2 3 hc1215 hc1216
theorem hok1214 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 3, none⟩, ⟨192, (some 192), 2, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] hc1214 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 3, none⟩, ⟨192, (some 192), 2, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] 2 3 hc1215 hc1216 (by decide) hok1215 hok1216

def hc1212 : HCert := HCert.splitE 2 2 hc1213 hc1214
theorem hok1212 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 2, none⟩, ⟨192, (some 192), 2, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] hc1212 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 2, none⟩, ⟨192, (some 192), 2, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] 2 2 hc1213 hc1214 (by decide) hok1213 hok1214

def hc1210 : HCert := HCert.splitE 1 3 hc1211 hc1212
theorem hok1210 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 3, none⟩, ⟨18, (some 18), 2, none⟩, ⟨192, (some 192), 2, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] hc1210 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 3, none⟩, ⟨18, (some 18), 2, none⟩, ⟨192, (some 192), 2, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] 1 3 hc1211 hc1212 (by decide) hok1211 hok1212

def hc1208 : HCert := HCert.splitE 1 2 hc1209 hc1210
theorem hok1208 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨192, (some 192), 2, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] hc1208 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨192, (some 192), 2, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] 1 2 hc1209 hc1210 (by decide) hok1209 hok1210

def hc1206 : HCert := HCert.splitE 0 3 hc1207 hc1208
theorem hok1206 : checkH holes [⟨2, (some 2), 3, none⟩, ⟨4, (some 4), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨192, (some 192), 2, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] hc1206 = true :=
  @splitE_okH holes [⟨2, (some 2), 3, none⟩, ⟨4, (some 4), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨192, (some 192), 2, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] 0 3 hc1207 hc1208 (by decide) hok1207 hok1208

def hc1204 : HCert := HCert.splitE 0 2 hc1205 hc1206
theorem hok1204 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨192, (some 192), 2, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] hc1204 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨192, (some 192), 2, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] 0 2 hc1205 hc1206 (by decide) hok1205 hok1206

def hc1202 : HCert := HCert.splitE 3 1 hc1203 hc1204
theorem hok1202 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨192, (some 192), 1, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] hc1202 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨192, (some 192), 1, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] 3 1 hc1203 hc1204 (by decide) hok1203 hok1204

def hc1200 : HCert := HCert.splitE 1 1 hc1201 hc1202
theorem hok1200 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 2, none⟩, ⟨192, (some 192), 1, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] hc1200 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 2, none⟩, ⟨192, (some 192), 1, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] 1 1 hc1201 hc1202 (by decide) hok1201 hok1202

def hc1198 : HCert := HCert.splitE 2 1 hc1199 hc1200
theorem hok1198 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨192, (some 192), 1, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] hc1198 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨192, (some 192), 1, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] 2 1 hc1199 hc1200 (by decide) hok1199 hok1200

def hc1196 : HCert := HCert.splitE 0 1 hc1197 hc1198
theorem hok1196 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨192, (some 192), 1, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] hc1196 = true :=
  @splitE_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨192, (some 192), 1, none⟩, ⟨196, none, 1, none⟩, ⟨198, none, 1, none⟩] 0 1 hc1197 hc1198 (by decide) hok1197 hok1198

def hc1194 : HCert := HCert.splitP 5 197 hc1195 hc1196
theorem hok1194 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨192, (some 192), 1, none⟩, ⟨196, none, 1, none⟩, ⟨197, none, 1, none⟩] hc1194 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨192, (some 192), 1, none⟩, ⟨196, none, 1, none⟩, ⟨197, none, 1, none⟩] 5 197 hc1195 hc1196 (by decide) hok1195 hok1196

def hc1193 : HCert := HCert.tight 4 hc1194
theorem hok1193 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨192, (some 192), 1, none⟩, ⟨196, none, 1, none⟩, ⟨194, none, 1, none⟩] hc1193 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨192, (some 192), 1, none⟩, ⟨196, none, 1, none⟩, ⟨194, none, 1, none⟩] 4 hc1194 (by decide) hok1194

def hc1191 : HCert := HCert.splitP 4 195 hc1192 hc1193
theorem hok1191 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨192, (some 192), 1, none⟩, ⟨193, none, 1, none⟩, ⟨194, none, 1, none⟩] hc1191 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨192, (some 192), 1, none⟩, ⟨193, none, 1, none⟩, ⟨194, none, 1, none⟩] 4 195 hc1192 hc1193 (by decide) hok1192 hok1193

def hc1190 : HCert := HCert.tight 4 hc1191
theorem hok1190 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨192, (some 192), 1, none⟩, ⟨193, none, 1, none⟩, ⟨21, none, 1, none⟩] hc1190 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨192, (some 192), 1, none⟩, ⟨193, none, 1, none⟩, ⟨21, none, 1, none⟩] 4 hc1191 (by decide) hok1191

def hc1189 : HCert := HCert.tight 3 hc1190
theorem hok1189 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨192, (some 192), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc1189 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨192, (some 192), 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 hc1190 (by decide) hok1190

def hc1300 : HCert := HCert.splitP 3 261 hc1301 hc1302
theorem hok1300 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨210, (some 312), 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc1300 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨210, (some 312), 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] 3 261 hc1301 hc1302 (by decide) hok1301 hok1302

def hc1299 : HCert := HCert.splitP 3 312 hc1300 hc1303
theorem hok1299 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨210, (some 315), 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc1299 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨210, (some 315), 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] 3 312 hc1300 hc1303 (by decide) hok1300 hok1303

def hc1298 : HCert := HCert.splitP 3 315 hc1299 hc1304
theorem hok1298 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨210, (some 420), 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc1298 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨210, (some 420), 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] 3 315 hc1299 hc1304 (by decide) hok1299 hok1304

def hc1297 : HCert := HCert.splitP 3 420 hc1298 hc1305
theorem hok1297 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨210, (some 421), 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc1297 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨210, (some 421), 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] 3 420 hc1298 hc1305 (by decide) hok1298 hok1305

def hc1296 : HCert := HCert.splitP 3 421 hc1297 hc1306
theorem hok1296 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc1296 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] 3 421 hc1297 hc1306 (by decide) hok1297 hok1306

def hc1294 : HCert := HCert.splitE 2 7 hc1295 hc1296
theorem hok1294 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 7, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc1294 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 7, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] 2 7 hc1295 hc1296 (by decide) hok1295 hok1296

def hc1292 : HCert := HCert.splitE 2 6 hc1293 hc1294
theorem hok1292 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 6, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc1292 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 6, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] 2 6 hc1293 hc1294 (by decide) hok1293 hok1294

def hc1290 : HCert := HCert.splitE 1 7 hc1291 hc1292
theorem hok1290 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 7, none⟩, ⟨18, (some 18), 6, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc1290 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 7, none⟩, ⟨18, (some 18), 6, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] 1 7 hc1291 hc1292 (by decide) hok1291 hok1292

def hc1288 : HCert := HCert.splitE 1 6 hc1289 hc1290
theorem hok1288 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc1288 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] 1 6 hc1289 hc1290 (by decide) hok1289 hok1290

def hc1286 : HCert := HCert.splitE 0 7 hc1287 hc1288
theorem hok1286 : checkH holes [⟨2, (some 2), 7, none⟩, ⟨4, (some 4), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc1286 = true :=
  @splitE_okH holes [⟨2, (some 2), 7, none⟩, ⟨4, (some 4), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] 0 7 hc1287 hc1288 (by decide) hok1287 hok1288

def hc1284 : HCert := HCert.splitE 0 6 hc1285 hc1286
theorem hok1284 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc1284 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] 0 6 hc1285 hc1286 (by decide) hok1285 hok1286

def hc1282 : HCert := HCert.splitE 1 5 hc1283 hc1284
theorem hok1282 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc1282 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] 1 5 hc1283 hc1284 (by decide) hok1283 hok1284

def hc1280 : HCert := HCert.splitE 2 5 hc1281 hc1282
theorem hok1280 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 5, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc1280 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 5, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] 2 5 hc1281 hc1282 (by decide) hok1281 hok1282

def hc1278 : HCert := HCert.splitE 2 4 hc1279 hc1280
theorem hok1278 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 4, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc1278 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨18, (some 18), 4, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] 2 4 hc1279 hc1280 (by decide) hok1279 hok1280

def hc1276 : HCert := HCert.splitE 1 4 hc1277 hc1278
theorem hok1276 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc1276 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] 1 4 hc1277 hc1278 (by decide) hok1277 hok1278

def hc1274 : HCert := HCert.splitE 0 5 hc1275 hc1276
theorem hok1274 : checkH holes [⟨2, (some 2), 5, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc1274 = true :=
  @splitE_okH holes [⟨2, (some 2), 5, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] 0 5 hc1275 hc1276 (by decide) hok1275 hok1276

def hc1272 : HCert := HCert.splitE 0 4 hc1273 hc1274
theorem hok1272 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc1272 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] 0 4 hc1273 hc1274 (by decide) hok1273 hok1274

def hc1270 : HCert := HCert.splitE 2 3 hc1271 hc1272
theorem hok1270 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 3, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc1270 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 3, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] 2 3 hc1271 hc1272 (by decide) hok1271 hok1272

def hc1268 : HCert := HCert.splitE 2 2 hc1269 hc1270
theorem hok1268 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 2, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc1268 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨18, (some 18), 2, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] 2 2 hc1269 hc1270 (by decide) hok1269 hok1270

def hc1266 : HCert := HCert.splitE 1 3 hc1267 hc1268
theorem hok1266 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 3, none⟩, ⟨18, (some 18), 2, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc1266 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 3, none⟩, ⟨18, (some 18), 2, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] 1 3 hc1267 hc1268 (by decide) hok1267 hok1268

def hc1264 : HCert := HCert.splitE 1 2 hc1265 hc1266
theorem hok1264 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc1264 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] 1 2 hc1265 hc1266 (by decide) hok1265 hok1266

def hc1262 : HCert := HCert.splitE 0 3 hc1263 hc1264
theorem hok1262 : checkH holes [⟨2, (some 2), 3, none⟩, ⟨4, (some 4), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc1262 = true :=
  @splitE_okH holes [⟨2, (some 2), 3, none⟩, ⟨4, (some 4), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] 0 3 hc1263 hc1264 (by decide) hok1263 hok1264

def hc1260 : HCert := HCert.splitE 0 2 hc1261 hc1262
theorem hok1260 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc1260 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] 0 2 hc1261 hc1262 (by decide) hok1261 hok1262

def hc1258 : HCert := HCert.splitE 1 1 hc1259 hc1260
theorem hok1258 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 2, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc1258 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 2, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] 1 1 hc1259 hc1260 (by decide) hok1259 hok1260

def hc1256 : HCert := HCert.splitE 2 1 hc1257 hc1258
theorem hok1256 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc1256 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] 2 1 hc1257 hc1258 (by decide) hok1257 hok1258

def hc1254 : HCert := HCert.splitE 0 1 hc1255 hc1256
theorem hok1254 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] hc1254 = true :=
  @splitE_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨226, none, 1, none⟩] 0 1 hc1255 hc1256 (by decide) hok1255 hok1256

def hc1252 : HCert := HCert.splitP 5 225 hc1253 hc1254
theorem hok1252 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨223, none, 1, none⟩] hc1252 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨223, none, 1, none⟩] 5 225 hc1253 hc1254 (by decide) hok1253 hok1254

def hc1251 : HCert := HCert.tight 4 hc1252
theorem hok1251 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨212, none, 1, none⟩] hc1251 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨210, none, 1, none⟩, ⟨222, none, 1, none⟩, ⟨212, none, 1, none⟩] 4 hc1252 (by decide) hok1252

def hc1249 : HCert := HCert.splitP 4 221 hc1250 hc1251
theorem hok1249 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨210, none, 1, none⟩, ⟨211, none, 1, none⟩, ⟨212, none, 1, none⟩] hc1249 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨210, none, 1, none⟩, ⟨211, none, 1, none⟩, ⟨212, none, 1, none⟩] 4 221 hc1250 hc1251 (by decide) hok1250 hok1251

def hc1248 : HCert := HCert.tight 4 hc1249
theorem hok1248 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨210, none, 1, none⟩, ⟨211, none, 1, none⟩, ⟨202, none, 1, none⟩] hc1248 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨210, none, 1, none⟩, ⟨211, none, 1, none⟩, ⟨202, none, 1, none⟩] 4 hc1249 (by decide) hok1249

def hc1247 : HCert := HCert.tight 3 hc1248
theorem hok1247 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨210, none, 1, none⟩, ⟨201, none, 1, none⟩, ⟨202, none, 1, none⟩] hc1247 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨210, none, 1, none⟩, ⟨201, none, 1, none⟩, ⟨202, none, 1, none⟩] 3 hc1248 (by decide) hok1248

def hc1245 : HCert := HCert.splitP 3 209 hc1246 hc1247
theorem hok1245 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨200, none, 1, none⟩, ⟨201, none, 1, none⟩, ⟨202, none, 1, none⟩] hc1245 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨200, none, 1, none⟩, ⟨201, none, 1, none⟩, ⟨202, none, 1, none⟩] 3 209 hc1246 hc1247 (by decide) hok1246 hok1247

def hc1244 : HCert := HCert.tight 4 hc1245
theorem hok1244 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨200, none, 1, none⟩, ⟨201, none, 1, none⟩, ⟨21, none, 1, none⟩] hc1244 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨200, none, 1, none⟩, ⟨201, none, 1, none⟩, ⟨21, none, 1, none⟩] 4 hc1245 (by decide) hok1245

def hc1243 : HCert := HCert.tight 3 hc1244
theorem hok1243 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨200, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc1243 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨200, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 hc1244 (by decide) hok1244

def hc1241 : HCert := HCert.splitP 3 199 hc1242 hc1243
theorem hok1241 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨199, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc1241 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨199, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 199 hc1242 hc1243 (by decide) hok1242 hok1243

def hc1239 : HCert := HCert.splitP 3 198 hc1240 hc1241
theorem hok1239 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨198, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc1239 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨198, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 198 hc1240 hc1241 (by decide) hok1240 hok1241

def hc1237 : HCert := HCert.splitP 3 197 hc1238 hc1239
theorem hok1237 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨197, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc1237 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨197, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 197 hc1238 hc1239 (by decide) hok1238 hok1239

def hc1235 : HCert := HCert.splitP 3 196 hc1236 hc1237
theorem hok1235 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨196, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc1235 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨196, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 196 hc1236 hc1237 (by decide) hok1236 hok1237

def hc1233 : HCert := HCert.splitP 3 195 hc1234 hc1235
theorem hok1233 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨193, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc1233 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨193, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 195 hc1234 hc1235 (by decide) hok1234 hok1235

def hc1188 : HCert := HCert.splitP 3 192 hc1189 hc1233
theorem hok1188 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨192, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc1188 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨192, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 192 hc1189 hc1233 (by decide) hok1189 hok1233

def hc1186 : HCert := HCert.splitP 3 191 hc1187 hc1188
theorem hok1186 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨191, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc1186 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨191, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 191 hc1187 hc1188 (by decide) hok1187 hok1188

def hc1182 : HCert := HCert.splitP 3 190 hc1183 hc1186
theorem hok1182 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨190, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc1182 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨190, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 190 hc1183 hc1186 (by decide) hok1183 hok1186

def hc1180 : HCert := HCert.splitP 3 189 hc1181 hc1182
theorem hok1180 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨181, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc1180 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨181, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 189 hc1181 hc1182 (by decide) hok1181 hok1182

def hc1178 : HCert := HCert.splitP 3 180 hc1179 hc1180
theorem hok1178 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨180, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc1178 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨180, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 180 hc1179 hc1180 (by decide) hok1179 hok1180

def hc1176 : HCert := HCert.splitP 3 179 hc1177 hc1178
theorem hok1176 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨179, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc1176 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨179, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 179 hc1177 hc1178 (by decide) hok1177 hok1178

def hc1174 : HCert := HCert.splitP 3 178 hc1175 hc1176
theorem hok1174 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨178, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc1174 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨178, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 178 hc1175 hc1176 (by decide) hok1175 hok1176

def hc1172 : HCert := HCert.splitP 3 177 hc1173 hc1174
theorem hok1172 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨173, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc1172 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨173, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 177 hc1173 hc1174 (by decide) hok1173 hok1174

def hc1109 : HCert := HCert.splitP 3 172 hc1110 hc1172
theorem hok1109 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨172, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc1109 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨172, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 172 hc1110 hc1172 (by decide) hok1110 hok1172

def hc1107 : HCert := HCert.splitP 3 171 hc1108 hc1109
theorem hok1107 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨167, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc1107 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨167, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 171 hc1108 hc1109 (by decide) hok1108 hok1109

def hc1103 : HCert := HCert.splitP 3 166 hc1104 hc1107
theorem hok1103 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc1103 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 166 hc1104 hc1107 (by decide) hok1104 hok1107

def hc1101 : HCert := HCert.splitP 3 165 hc1102 hc1103
theorem hok1101 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨163, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc1101 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨163, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 165 hc1102 hc1103 (by decide) hok1102 hok1103

def hc1097 : HCert := HCert.splitP 3 162 hc1098 hc1101
theorem hok1097 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨162, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc1097 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨162, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 162 hc1098 hc1101 (by decide) hok1098 hok1101

def hc1095 : HCert := HCert.splitP 3 161 hc1096 hc1097
theorem hok1095 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨157, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc1095 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨157, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 161 hc1096 hc1097 (by decide) hok1096 hok1097

def hc990 : HCert := HCert.splitP 3 156 hc991 hc1095
theorem hok990 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨156, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc990 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨156, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 156 hc991 hc1095 (by decide) hok991 hok1095

def hc988 : HCert := HCert.splitP 3 155 hc989 hc990
theorem hok988 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨151, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc988 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨151, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 155 hc989 hc990 (by decide) hok989 hok990

def hc984 : HCert := HCert.splitP 3 150 hc985 hc988
theorem hok984 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨150, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc984 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨150, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 150 hc985 hc988 (by decide) hok985 hok988

def hc982 : HCert := HCert.splitP 3 149 hc983 hc984
theorem hok982 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨149, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc982 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨149, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 149 hc983 hc984 (by decide) hok983 hok984

def hc978 : HCert := HCert.splitP 3 148 hc979 hc982
theorem hok978 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨148, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc978 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨148, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 148 hc979 hc982 (by decide) hok979 hok982

def hc976 : HCert := HCert.splitP 3 147 hc977 hc978
theorem hok976 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨139, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc976 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨139, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 147 hc977 hc978 (by decide) hok977 hok978

def hc972 : HCert := HCert.splitP 3 138 hc973 hc976
theorem hok972 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc972 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 138 hc973 hc976 (by decide) hok973 hok976

def hc970 : HCert := HCert.splitP 3 137 hc971 hc972
theorem hok970 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨137, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc970 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨137, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 137 hc971 hc972 (by decide) hok971 hok972

def hc966 : HCert := HCert.splitP 3 136 hc967 hc970
theorem hok966 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨136, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc966 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨136, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 136 hc967 hc970 (by decide) hok967 hok970

def hc964 : HCert := HCert.splitP 3 135 hc965 hc966
theorem hok964 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨131, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc964 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨131, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 135 hc965 hc966 (by decide) hok965 hok966

def hc960 : HCert := HCert.splitP 3 130 hc961 hc964
theorem hok960 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨130, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc960 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨130, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 130 hc961 hc964 (by decide) hok961 hok964

def hc958 : HCert := HCert.splitP 3 129 hc959 hc960
theorem hok958 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨127, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc958 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨127, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 129 hc959 hc960 (by decide) hok959 hok960

def hc954 : HCert := HCert.splitP 3 126 hc955 hc958
theorem hok954 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨126, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc954 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨126, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 126 hc955 hc958 (by decide) hok955 hok958

def hc952 : HCert := HCert.splitP 3 125 hc953 hc954
theorem hok952 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨113, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc952 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨113, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 125 hc953 hc954 (by decide) hok953 hok954

def hc948 : HCert := HCert.splitP 3 112 hc949 hc952
theorem hok948 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨112, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc948 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨112, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 112 hc949 hc952 (by decide) hok949 hok952

def hc946 : HCert := HCert.splitP 3 111 hc947 hc948
theorem hok946 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨109, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc946 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨109, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 111 hc947 hc948 (by decide) hok947 hok948

def hc942 : HCert := HCert.splitP 3 108 hc943 hc946
theorem hok942 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨108, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc942 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨108, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 108 hc943 hc946 (by decide) hok943 hok946

def hc940 : HCert := HCert.splitP 3 107 hc941 hc942
theorem hok940 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨107, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc940 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨107, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 107 hc941 hc942 (by decide) hok941 hok942

def hc936 : HCert := HCert.splitP 3 106 hc937 hc940
theorem hok936 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨106, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc936 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨106, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 106 hc937 hc940 (by decide) hok937 hok940

def hc934 : HCert := HCert.splitP 3 105 hc935 hc936
theorem hok934 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨103, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc934 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨103, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 105 hc935 hc936 (by decide) hok935 hok936

def hc930 : HCert := HCert.splitP 3 102 hc931 hc934
theorem hok930 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨102, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc930 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨102, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 102 hc931 hc934 (by decide) hok931 hok934

def hc928 : HCert := HCert.splitP 3 101 hc929 hc930
theorem hok928 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨101, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc928 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨101, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 101 hc929 hc930 (by decide) hok929 hok930

def hc924 : HCert := HCert.splitP 3 100 hc925 hc928
theorem hok924 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨100, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc924 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨100, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 100 hc925 hc928 (by decide) hok925 hok928

def hc922 : HCert := HCert.splitP 3 99 hc923 hc924
theorem hok922 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨97, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc922 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨97, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 99 hc923 hc924 (by decide) hok923 hok924

def hc918 : HCert := HCert.splitP 3 96 hc919 hc922
theorem hok918 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨96, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc918 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨96, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 96 hc919 hc922 (by decide) hok919 hok922

def hc916 : HCert := HCert.splitP 3 95 hc917 hc918
theorem hok916 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨89, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc916 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨89, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 95 hc917 hc918 (by decide) hok917 hok918

def hc914 : HCert := HCert.splitP 3 88 hc915 hc916
theorem hok914 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨88, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc914 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨88, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 88 hc915 hc916 (by decide) hok915 hok916

def hc912 : HCert := HCert.splitP 3 87 hc913 hc914
theorem hok912 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨83, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc912 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨83, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 87 hc913 hc914 (by decide) hok913 hok914

def hc910 : HCert := HCert.splitP 3 82 hc911 hc912
theorem hok910 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨82, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc910 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨82, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 82 hc911 hc912 (by decide) hok911 hok912

def hc908 : HCert := HCert.splitP 3 81 hc909 hc910
theorem hok908 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨79, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc908 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨79, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 81 hc909 hc910 (by decide) hok909 hok910

def hc906 : HCert := HCert.splitP 3 78 hc907 hc908
theorem hok906 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨78, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc906 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨78, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 78 hc907 hc908 (by decide) hok907 hok908

def hc904 : HCert := HCert.splitP 3 77 hc905 hc906
theorem hok904 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨73, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc904 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨73, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 77 hc905 hc906 (by decide) hok905 hok906

def hc902 : HCert := HCert.splitP 3 72 hc903 hc904
theorem hok902 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨72, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc902 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨72, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 72 hc903 hc904 (by decide) hok903 hok904

def hc900 : HCert := HCert.splitP 3 71 hc901 hc902
theorem hok900 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨71, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc900 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨71, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 71 hc901 hc902 (by decide) hok901 hok902

def hc898 : HCert := HCert.splitP 3 70 hc899 hc900
theorem hok898 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨70, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc898 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨70, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 70 hc899 hc900 (by decide) hok899 hok900

def hc896 : HCert := HCert.splitP 3 69 hc897 hc898
theorem hok896 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨67, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc896 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨67, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 69 hc897 hc898 (by decide) hok897 hok898

def hc894 : HCert := HCert.splitP 3 66 hc895 hc896
theorem hok894 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨66, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc894 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨66, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 66 hc895 hc896 (by decide) hok895 hok896

def hc892 : HCert := HCert.splitP 3 65 hc893 hc894
theorem hok892 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨61, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc892 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨61, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 65 hc893 hc894 (by decide) hok893 hok894

def hc890 : HCert := HCert.splitP 3 60 hc891 hc892
theorem hok890 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨60, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc890 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨60, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 60 hc891 hc892 (by decide) hok891 hok892

def hc888 : HCert := HCert.splitP 3 59 hc889 hc890
theorem hok888 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨59, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc888 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨59, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 59 hc889 hc890 (by decide) hok889 hok890

def hc886 : HCert := HCert.splitP 3 58 hc887 hc888
theorem hok886 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨58, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc886 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨58, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 58 hc887 hc888 (by decide) hok887 hok888

def hc884 : HCert := HCert.splitP 3 57 hc885 hc886
theorem hok884 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨53, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc884 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨53, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 57 hc885 hc886 (by decide) hok885 hok886

def hc882 : HCert := HCert.splitP 3 52 hc883 hc884
theorem hok882 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨52, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc882 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨52, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 52 hc883 hc884 (by decide) hok883 hok884

def hc880 : HCert := HCert.splitP 3 51 hc881 hc882
theorem hok880 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨47, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc880 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨47, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 51 hc881 hc882 (by decide) hok881 hok882

def hc878 : HCert := HCert.splitP 3 46 hc879 hc880
theorem hok878 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨46, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc878 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨46, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 46 hc879 hc880 (by decide) hok879 hok880

def hc876 : HCert := HCert.splitP 3 45 hc877 hc878
theorem hok876 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨43, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc876 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨43, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 45 hc877 hc878 (by decide) hok877 hok878

def hc874 : HCert := HCert.splitP 3 42 hc875 hc876
theorem hok874 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨42, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc874 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨42, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 42 hc875 hc876 (by decide) hok875 hok876

def hc872 : HCert := HCert.splitP 3 41 hc873 hc874
theorem hok872 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨41, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc872 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨41, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 41 hc873 hc874 (by decide) hok873 hok874

def hc870 : HCert := HCert.splitP 3 40 hc871 hc872
theorem hok870 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨40, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc870 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨40, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 40 hc871 hc872 (by decide) hok871 hok872

def hc868 : HCert := HCert.splitP 3 39 hc869 hc870
theorem hok868 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨37, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc868 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨37, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 39 hc869 hc870 (by decide) hok869 hok870

def hc866 : HCert := HCert.splitP 3 36 hc867 hc868
theorem hok866 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨36, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc866 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨36, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 36 hc867 hc868 (by decide) hok867 hok868

def hc864 : HCert := HCert.splitP 3 35 hc865 hc866
theorem hok864 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨31, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc864 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨31, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 35 hc865 hc866 (by decide) hok865 hok866

def hc862 : HCert := HCert.splitP 3 30 hc863 hc864
theorem hok862 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨30, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc862 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨30, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 30 hc863 hc864 (by decide) hok863 hok864

def hc860 : HCert := HCert.splitP 3 29 hc861 hc862
theorem hok860 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨29, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc860 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨29, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 29 hc861 hc862 (by decide) hok861 hok862

def hc858 : HCert := HCert.splitP 3 28 hc859 hc860
theorem hok858 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨28, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc858 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨28, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 28 hc859 hc860 (by decide) hok859 hok860

def hc856 : HCert := HCert.splitP 3 27 hc857 hc858
theorem hok856 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨23, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc856 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨23, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 27 hc857 hc858 (by decide) hok857 hok858

def hc764 : HCert := HCert.splitP 3 22 hc765 hc856
theorem hok764 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨22, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc764 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨22, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 22 hc765 hc856 (by decide) hok765 hok856

def hc762 : HCert := HCert.splitP 3 21 hc763 hc764
theorem hok762 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨19, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] hc762 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨19, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨21, none, 1, none⟩] 3 21 hc763 hc764 (by decide) hok763 hok764

def hc761 : HCert := HCert.tight 4 hc762
theorem hok761 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨19, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨8, none, 1, none⟩] hc761 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨19, none, 1, none⟩, ⟨20, none, 1, none⟩, ⟨8, none, 1, none⟩] 4 hc762 (by decide) hok762

def hc760 : HCert := HCert.tight 3 hc761
theorem hok760 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨19, none, 1, none⟩, ⟨7, none, 1, none⟩, ⟨8, none, 1, none⟩] hc760 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨19, none, 1, none⟩, ⟨7, none, 1, none⟩, ⟨8, none, 1, none⟩] 3 hc761 (by decide) hok761

def hc759 : HCert := HCert.tight 2 hc760
theorem hok759 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨6, none, 1, none⟩, ⟨7, none, 1, none⟩, ⟨8, none, 1, none⟩] hc759 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨6, none, 1, none⟩, ⟨7, none, 1, none⟩, ⟨8, none, 1, none⟩] 2 hc760 (by decide) hok760

def hc1341 : HCert := HCert.tight 4 hc1342
theorem hok1341 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨53, none, 1, none⟩, ⟨25, none, 1, none⟩] hc1341 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨53, none, 1, none⟩, ⟨25, none, 1, none⟩] 4 hc1342 (by decide) hok1342

def hc1340 : HCert := HCert.tight 3 hc1341
theorem hok1340 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] hc1340 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] 3 hc1341 (by decide) hok1341

def hc1347 : HCert := HCert.tight 4 hc1348
theorem hok1347 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨58, (some 58), 1, none⟩, ⟨59, none, 1, none⟩, ⟨25, none, 1, none⟩] hc1347 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨58, (some 58), 1, none⟩, ⟨59, none, 1, none⟩, ⟨25, none, 1, none⟩] 4 hc1348 (by decide) hok1348

def hc1346 : HCert := HCert.tight 3 hc1347
theorem hok1346 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨58, (some 58), 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] hc1346 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨58, (some 58), 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] 3 hc1347 (by decide) hok1347

def hc1353 : HCert := HCert.tight 4 hc1354
theorem hok1353 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨61, none, 1, none⟩, ⟨25, none, 1, none⟩] hc1353 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨61, none, 1, none⟩, ⟨25, none, 1, none⟩] 4 hc1354 (by decide) hok1354

def hc1352 : HCert := HCert.tight 3 hc1353
theorem hok1352 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] hc1352 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] 3 hc1353 (by decide) hok1353

def hc1359 : HCert := HCert.tight 4 hc1360
theorem hok1359 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨66, (some 66), 1, none⟩, ⟨67, none, 1, none⟩, ⟨25, none, 1, none⟩] hc1359 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨66, (some 66), 1, none⟩, ⟨67, none, 1, none⟩, ⟨25, none, 1, none⟩] 4 hc1360 (by decide) hok1360

def hc1358 : HCert := HCert.tight 3 hc1359
theorem hok1358 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨66, (some 66), 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] hc1358 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨66, (some 66), 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] 3 hc1359 (by decide) hok1359

def hc1467 : HCert := HCert.splitE 4 6 hc1468 hc1469
theorem hok1467 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨70, (some 70), 8, none⟩, ⟨172, (some 172), 6, none⟩, ⟨178, none, 1, none⟩] hc1467 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨70, (some 70), 8, none⟩, ⟨172, (some 172), 6, none⟩, ⟨178, none, 1, none⟩] 4 6 hc1468 hc1469 (by decide) hok1468 hok1469

def hc1465 : HCert := HCert.splitE 4 5 hc1466 hc1467
theorem hok1465 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨70, (some 70), 8, none⟩, ⟨172, (some 172), 5, none⟩, ⟨178, none, 1, none⟩] hc1465 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨70, (some 70), 8, none⟩, ⟨172, (some 172), 5, none⟩, ⟨178, none, 1, none⟩] 4 5 hc1466 hc1467 (by decide) hok1466 hok1467

def hc1463 : HCert := HCert.splitE 4 4 hc1464 hc1465
theorem hok1463 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨70, (some 70), 8, none⟩, ⟨172, (some 172), 4, none⟩, ⟨178, none, 1, none⟩] hc1463 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨70, (some 70), 8, none⟩, ⟨172, (some 172), 4, none⟩, ⟨178, none, 1, none⟩] 4 4 hc1464 hc1465 (by decide) hok1464 hok1465

def hc1461 : HCert := HCert.splitE 4 3 hc1462 hc1463
theorem hok1461 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨70, (some 70), 8, none⟩, ⟨172, (some 172), 3, none⟩, ⟨178, none, 1, none⟩] hc1461 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨70, (some 70), 8, none⟩, ⟨172, (some 172), 3, none⟩, ⟨178, none, 1, none⟩] 4 3 hc1462 hc1463 (by decide) hok1462 hok1463

def hc1459 : HCert := HCert.splitE 4 2 hc1460 hc1461
theorem hok1459 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨70, (some 70), 8, none⟩, ⟨172, (some 172), 2, none⟩, ⟨178, none, 1, none⟩] hc1459 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨70, (some 70), 8, none⟩, ⟨172, (some 172), 2, none⟩, ⟨178, none, 1, none⟩] 4 2 hc1460 hc1461 (by decide) hok1460 hok1461

def hc1457 : HCert := HCert.splitE 4 1 hc1458 hc1459
theorem hok1457 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨70, (some 70), 8, none⟩, ⟨172, (some 172), 1, none⟩, ⟨178, none, 1, none⟩] hc1457 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨70, (some 70), 8, none⟩, ⟨172, (some 172), 1, none⟩, ⟨178, none, 1, none⟩] 4 1 hc1458 hc1459 (by decide) hok1458 hok1459

def hc1455 : HCert := HCert.splitP 5 177 hc1456 hc1457
theorem hok1455 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨70, (some 70), 8, none⟩, ⟨172, (some 172), 1, none⟩, ⟨173, none, 1, none⟩] hc1455 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨70, (some 70), 8, none⟩, ⟨172, (some 172), 1, none⟩, ⟨173, none, 1, none⟩] 5 177 hc1456 hc1457 (by decide) hok1456 hok1457

def hc1454 : HCert := HCert.tight 4 hc1455
theorem hok1454 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨70, (some 70), 8, none⟩, ⟨172, (some 172), 1, none⟩, ⟨172, none, 1, none⟩] hc1454 = true :=
  @tight_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨70, (some 70), 8, none⟩, ⟨172, (some 172), 1, none⟩, ⟨172, none, 1, none⟩] 4 hc1455 (by decide) hok1455

def hc1452 : HCert := HCert.splitP 4 171 hc1453 hc1454
theorem hok1452 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨70, (some 70), 8, none⟩, ⟨170, (some 172), 1, none⟩, ⟨172, none, 1, none⟩] hc1452 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨70, (some 70), 8, none⟩, ⟨170, (some 172), 1, none⟩, ⟨172, none, 1, none⟩] 4 171 hc1453 hc1454 (by decide) hok1453 hok1454

def hc1450 : HCert := HCert.splitP 4 169 hc1451 hc1452
theorem hok1450 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨70, (some 70), 8, none⟩, ⟨166, (some 172), 1, none⟩, ⟨172, none, 1, none⟩] hc1450 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨70, (some 70), 8, none⟩, ⟨166, (some 172), 1, none⟩, ⟨172, none, 1, none⟩] 4 169 hc1451 hc1452 (by decide) hok1451 hok1452

def hc1449 : HCert := HCert.splitP 4 172 hc1450 hc1470
theorem hok1449 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨70, (some 70), 8, none⟩, ⟨166, (some 178), 1, none⟩, ⟨172, none, 1, none⟩] hc1449 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨70, (some 70), 8, none⟩, ⟨166, (some 178), 1, none⟩, ⟨172, none, 1, none⟩] 4 172 hc1450 hc1470 (by decide) hok1450 hok1470

def hc1447 : HCert := HCert.splitP 5 171 hc1448 hc1449
theorem hok1447 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨70, (some 70), 8, none⟩, ⟨166, (some 178), 1, none⟩, ⟨167, none, 1, none⟩] hc1447 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨70, (some 70), 8, none⟩, ⟨166, (some 178), 1, none⟩, ⟨167, none, 1, none⟩] 5 171 hc1448 hc1449 (by decide) hok1448 hok1449

def hc1446 : HCert := HCert.tight 4 hc1447
theorem hok1446 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨70, (some 70), 8, none⟩, ⟨166, (some 178), 1, none⟩, ⟨165, none, 1, none⟩] hc1446 = true :=
  @tight_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨70, (some 70), 8, none⟩, ⟨166, (some 178), 1, none⟩, ⟨165, none, 1, none⟩] 4 hc1447 (by decide) hok1447

def hc1444 : HCert := HCert.splitP 4 165 hc1445 hc1446
theorem hok1444 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨70, (some 70), 8, none⟩, ⟨164, (some 178), 1, none⟩, ⟨165, none, 1, none⟩] hc1444 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨70, (some 70), 8, none⟩, ⟨164, (some 178), 1, none⟩, ⟨165, none, 1, none⟩] 4 165 hc1445 hc1446 (by decide) hok1445 hok1446

def hc1443 : HCert := HCert.tight 4 hc1444
theorem hok1443 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨70, (some 70), 8, none⟩, ⟨164, (some 178), 1, none⟩, ⟨150, none, 1, none⟩] hc1443 = true :=
  @tight_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨70, (some 70), 8, none⟩, ⟨164, (some 178), 1, none⟩, ⟨150, none, 1, none⟩] 4 hc1444 (by decide) hok1444

def hc1441 : HCert := HCert.splitP 4 163 hc1442 hc1443
theorem hok1441 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨70, (some 70), 8, none⟩, ⟨148, (some 178), 1, none⟩, ⟨150, none, 1, none⟩] hc1441 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨70, (some 70), 8, none⟩, ⟨148, (some 178), 1, none⟩, ⟨150, none, 1, none⟩] 4 163 hc1442 hc1443 (by decide) hok1442 hok1443

def hc1440 : HCert := HCert.splitP 4 178 hc1441 hc1471
theorem hok1440 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨70, (some 70), 8, none⟩, ⟨148, (some 179), 1, none⟩, ⟨150, none, 1, none⟩] hc1440 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨70, (some 70), 8, none⟩, ⟨148, (some 179), 1, none⟩, ⟨150, none, 1, none⟩] 4 178 hc1441 hc1471 (by decide) hok1441 hok1471

def hc1439 : HCert := HCert.splitP 4 179 hc1440 hc1472
theorem hok1439 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨70, (some 70), 8, none⟩, ⟨148, (some 210), 1, none⟩, ⟨150, none, 1, none⟩] hc1439 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨70, (some 70), 8, none⟩, ⟨148, (some 210), 1, none⟩, ⟨150, none, 1, none⟩] 4 179 hc1440 hc1472 (by decide) hok1440 hok1472

def hc1438 : HCert := HCert.splitP 4 210 hc1439 hc1473
theorem hok1438 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨70, (some 70), 8, none⟩, ⟨148, (some 220), 1, none⟩, ⟨150, none, 1, none⟩] hc1438 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨70, (some 70), 8, none⟩, ⟨148, (some 220), 1, none⟩, ⟨150, none, 1, none⟩] 4 210 hc1439 hc1473 (by decide) hok1439 hok1473

def hc1437 : HCert := HCert.splitP 4 220 hc1438 hc1474
theorem hok1437 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨70, (some 70), 8, none⟩, ⟨148, (some 292), 1, none⟩, ⟨150, none, 1, none⟩] hc1437 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨70, (some 70), 8, none⟩, ⟨148, (some 292), 1, none⟩, ⟨150, none, 1, none⟩] 4 220 hc1438 hc1474 (by decide) hok1438 hok1474

def hc1436 : HCert := HCert.splitP 4 292 hc1437 hc1475
theorem hok1436 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨70, (some 70), 8, none⟩, ⟨148, (some 297), 1, none⟩, ⟨150, none, 1, none⟩] hc1436 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨70, (some 70), 8, none⟩, ⟨148, (some 297), 1, none⟩, ⟨150, none, 1, none⟩] 4 292 hc1437 hc1475 (by decide) hok1437 hok1475

def hc1435 : HCert := HCert.splitP 4 297 hc1436 hc1476
theorem hok1435 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨70, (some 70), 8, none⟩, ⟨148, none, 1, none⟩, ⟨150, none, 1, none⟩] hc1435 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨70, (some 70), 8, none⟩, ⟨148, none, 1, none⟩, ⟨150, none, 1, none⟩] 4 297 hc1436 hc1476 (by decide) hok1436 hok1476

def hc1433 : HCert := HCert.splitP 5 149 hc1434 hc1435
theorem hok1433 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨70, (some 70), 8, none⟩, ⟨148, none, 1, none⟩, ⟨149, none, 1, none⟩] hc1433 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨70, (some 70), 8, none⟩, ⟨148, none, 1, none⟩, ⟨149, none, 1, none⟩] 5 149 hc1434 hc1435 (by decide) hok1434 hok1435

def hc1432 : HCert := HCert.tight 4 hc1433
theorem hok1432 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨70, (some 70), 8, none⟩, ⟨148, none, 1, none⟩, ⟨147, none, 1, none⟩] hc1432 = true :=
  @tight_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨70, (some 70), 8, none⟩, ⟨148, none, 1, none⟩, ⟨147, none, 1, none⟩] 4 hc1433 (by decide) hok1433

def hc1430 : HCert := HCert.splitP 4 147 hc1431 hc1432
theorem hok1430 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨70, (some 70), 8, none⟩, ⟨146, none, 1, none⟩, ⟨147, none, 1, none⟩] hc1430 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨70, (some 70), 8, none⟩, ⟨146, none, 1, none⟩, ⟨147, none, 1, none⟩] 4 147 hc1431 hc1432 (by decide) hok1431 hok1432

def hc1429 : HCert := HCert.tight 4 hc1430
theorem hok1429 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨70, (some 70), 8, none⟩, ⟨146, none, 1, none⟩, ⟨78, none, 1, none⟩] hc1429 = true :=
  @tight_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨70, (some 70), 8, none⟩, ⟨146, none, 1, none⟩, ⟨78, none, 1, none⟩] 4 hc1430 (by decide) hok1430

def hc1427 : HCert := HCert.splitP 4 145 hc1428 hc1429
theorem hok1427 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨70, (some 70), 8, none⟩, ⟨72, none, 1, none⟩, ⟨78, none, 1, none⟩] hc1427 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨70, (some 70), 8, none⟩, ⟨72, none, 1, none⟩, ⟨78, none, 1, none⟩] 4 145 hc1428 hc1429 (by decide) hok1428 hok1429

def hc1425 : HCert := HCert.splitE 3 7 hc1426 hc1427
theorem hok1425 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨70, (some 70), 7, none⟩, ⟨72, none, 1, none⟩, ⟨78, none, 1, none⟩] hc1425 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨70, (some 70), 7, none⟩, ⟨72, none, 1, none⟩, ⟨78, none, 1, none⟩] 3 7 hc1426 hc1427 (by decide) hok1426 hok1427

def hc1423 : HCert := HCert.splitE 3 6 hc1424 hc1425
theorem hok1423 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨70, (some 70), 6, none⟩, ⟨72, none, 1, none⟩, ⟨78, none, 1, none⟩] hc1423 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨70, (some 70), 6, none⟩, ⟨72, none, 1, none⟩, ⟨78, none, 1, none⟩] 3 6 hc1424 hc1425 (by decide) hok1424 hok1425

def hc1421 : HCert := HCert.splitE 2 7 hc1422 hc1423
theorem hok1421 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 7, none⟩, ⟨70, (some 70), 6, none⟩, ⟨72, none, 1, none⟩, ⟨78, none, 1, none⟩] hc1421 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 7, none⟩, ⟨70, (some 70), 6, none⟩, ⟨72, none, 1, none⟩, ⟨78, none, 1, none⟩] 2 7 hc1422 hc1423 (by decide) hok1422 hok1423

def hc1419 : HCert := HCert.splitE 2 6 hc1420 hc1421
theorem hok1419 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 6, none⟩, ⟨70, (some 70), 6, none⟩, ⟨72, none, 1, none⟩, ⟨78, none, 1, none⟩] hc1419 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 6, none⟩, ⟨70, (some 70), 6, none⟩, ⟨72, none, 1, none⟩, ⟨78, none, 1, none⟩] 2 6 hc1420 hc1421 (by decide) hok1420 hok1421

def hc1417 : HCert := HCert.splitE 1 7 hc1418 hc1419
theorem hok1417 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 7, none⟩, ⟨22, (some 22), 6, none⟩, ⟨70, (some 70), 6, none⟩, ⟨72, none, 1, none⟩, ⟨78, none, 1, none⟩] hc1417 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 7, none⟩, ⟨22, (some 22), 6, none⟩, ⟨70, (some 70), 6, none⟩, ⟨72, none, 1, none⟩, ⟨78, none, 1, none⟩] 1 7 hc1418 hc1419 (by decide) hok1418 hok1419

def hc1415 : HCert := HCert.splitE 1 6 hc1416 hc1417
theorem hok1415 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 6, none⟩, ⟨22, (some 22), 6, none⟩, ⟨70, (some 70), 6, none⟩, ⟨72, none, 1, none⟩, ⟨78, none, 1, none⟩] hc1415 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 6, none⟩, ⟨22, (some 22), 6, none⟩, ⟨70, (some 70), 6, none⟩, ⟨72, none, 1, none⟩, ⟨78, none, 1, none⟩] 1 6 hc1416 hc1417 (by decide) hok1416 hok1417

def hc1413 : HCert := HCert.splitE 0 7 hc1414 hc1415
theorem hok1413 : checkH holes [⟨2, (some 2), 7, none⟩, ⟨4, (some 4), 6, none⟩, ⟨22, (some 22), 6, none⟩, ⟨70, (some 70), 6, none⟩, ⟨72, none, 1, none⟩, ⟨78, none, 1, none⟩] hc1413 = true :=
  @splitE_okH holes [⟨2, (some 2), 7, none⟩, ⟨4, (some 4), 6, none⟩, ⟨22, (some 22), 6, none⟩, ⟨70, (some 70), 6, none⟩, ⟨72, none, 1, none⟩, ⟨78, none, 1, none⟩] 0 7 hc1414 hc1415 (by decide) hok1414 hok1415

def hc1411 : HCert := HCert.splitE 0 6 hc1412 hc1413
theorem hok1411 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 6, none⟩, ⟨22, (some 22), 6, none⟩, ⟨70, (some 70), 6, none⟩, ⟨72, none, 1, none⟩, ⟨78, none, 1, none⟩] hc1411 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 6, none⟩, ⟨22, (some 22), 6, none⟩, ⟨70, (some 70), 6, none⟩, ⟨72, none, 1, none⟩, ⟨78, none, 1, none⟩] 0 6 hc1412 hc1413 (by decide) hok1412 hok1413

def hc1409 : HCert := HCert.splitE 1 5 hc1410 hc1411
theorem hok1409 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨22, (some 22), 6, none⟩, ⟨70, (some 70), 6, none⟩, ⟨72, none, 1, none⟩, ⟨78, none, 1, none⟩] hc1409 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨22, (some 22), 6, none⟩, ⟨70, (some 70), 6, none⟩, ⟨72, none, 1, none⟩, ⟨78, none, 1, none⟩] 1 5 hc1410 hc1411 (by decide) hok1410 hok1411

def hc1407 : HCert := HCert.splitE 3 5 hc1408 hc1409
theorem hok1407 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨22, (some 22), 6, none⟩, ⟨70, (some 70), 5, none⟩, ⟨72, none, 1, none⟩, ⟨78, none, 1, none⟩] hc1407 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨22, (some 22), 6, none⟩, ⟨70, (some 70), 5, none⟩, ⟨72, none, 1, none⟩, ⟨78, none, 1, none⟩] 3 5 hc1408 hc1409 (by decide) hok1408 hok1409

def hc1405 : HCert := HCert.splitE 3 4 hc1406 hc1407
theorem hok1405 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨22, (some 22), 6, none⟩, ⟨70, (some 70), 4, none⟩, ⟨72, none, 1, none⟩, ⟨78, none, 1, none⟩] hc1405 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨22, (some 22), 6, none⟩, ⟨70, (some 70), 4, none⟩, ⟨72, none, 1, none⟩, ⟨78, none, 1, none⟩] 3 4 hc1406 hc1407 (by decide) hok1406 hok1407

def hc1403 : HCert := HCert.splitE 2 5 hc1404 hc1405
theorem hok1403 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨22, (some 22), 5, none⟩, ⟨70, (some 70), 4, none⟩, ⟨72, none, 1, none⟩, ⟨78, none, 1, none⟩] hc1403 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨22, (some 22), 5, none⟩, ⟨70, (some 70), 4, none⟩, ⟨72, none, 1, none⟩, ⟨78, none, 1, none⟩] 2 5 hc1404 hc1405 (by decide) hok1404 hok1405

def hc1401 : HCert := HCert.splitE 2 4 hc1402 hc1403
theorem hok1401 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨22, (some 22), 4, none⟩, ⟨70, (some 70), 4, none⟩, ⟨72, none, 1, none⟩, ⟨78, none, 1, none⟩] hc1401 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨22, (some 22), 4, none⟩, ⟨70, (some 70), 4, none⟩, ⟨72, none, 1, none⟩, ⟨78, none, 1, none⟩] 2 4 hc1402 hc1403 (by decide) hok1402 hok1403

def hc1399 : HCert := HCert.splitE 1 4 hc1400 hc1401
theorem hok1399 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 4, none⟩, ⟨22, (some 22), 4, none⟩, ⟨70, (some 70), 4, none⟩, ⟨72, none, 1, none⟩, ⟨78, none, 1, none⟩] hc1399 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 4, none⟩, ⟨22, (some 22), 4, none⟩, ⟨70, (some 70), 4, none⟩, ⟨72, none, 1, none⟩, ⟨78, none, 1, none⟩] 1 4 hc1400 hc1401 (by decide) hok1400 hok1401

def hc1397 : HCert := HCert.splitE 0 5 hc1398 hc1399
theorem hok1397 : checkH holes [⟨2, (some 2), 5, none⟩, ⟨4, (some 4), 4, none⟩, ⟨22, (some 22), 4, none⟩, ⟨70, (some 70), 4, none⟩, ⟨72, none, 1, none⟩, ⟨78, none, 1, none⟩] hc1397 = true :=
  @splitE_okH holes [⟨2, (some 2), 5, none⟩, ⟨4, (some 4), 4, none⟩, ⟨22, (some 22), 4, none⟩, ⟨70, (some 70), 4, none⟩, ⟨72, none, 1, none⟩, ⟨78, none, 1, none⟩] 0 5 hc1398 hc1399 (by decide) hok1398 hok1399

def hc1395 : HCert := HCert.splitE 0 4 hc1396 hc1397
theorem hok1395 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨22, (some 22), 4, none⟩, ⟨70, (some 70), 4, none⟩, ⟨72, none, 1, none⟩, ⟨78, none, 1, none⟩] hc1395 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨22, (some 22), 4, none⟩, ⟨70, (some 70), 4, none⟩, ⟨72, none, 1, none⟩, ⟨78, none, 1, none⟩] 0 4 hc1396 hc1397 (by decide) hok1396 hok1397

def hc1393 : HCert := HCert.splitE 3 3 hc1394 hc1395
theorem hok1393 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨22, (some 22), 4, none⟩, ⟨70, (some 70), 3, none⟩, ⟨72, none, 1, none⟩, ⟨78, none, 1, none⟩] hc1393 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨22, (some 22), 4, none⟩, ⟨70, (some 70), 3, none⟩, ⟨72, none, 1, none⟩, ⟨78, none, 1, none⟩] 3 3 hc1394 hc1395 (by decide) hok1394 hok1395

def hc1391 : HCert := HCert.splitE 3 2 hc1392 hc1393
theorem hok1391 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨22, (some 22), 4, none⟩, ⟨70, (some 70), 2, none⟩, ⟨72, none, 1, none⟩, ⟨78, none, 1, none⟩] hc1391 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨22, (some 22), 4, none⟩, ⟨70, (some 70), 2, none⟩, ⟨72, none, 1, none⟩, ⟨78, none, 1, none⟩] 3 2 hc1392 hc1393 (by decide) hok1392 hok1393

def hc1389 : HCert := HCert.splitE 2 3 hc1390 hc1391
theorem hok1389 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨22, (some 22), 3, none⟩, ⟨70, (some 70), 2, none⟩, ⟨72, none, 1, none⟩, ⟨78, none, 1, none⟩] hc1389 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨22, (some 22), 3, none⟩, ⟨70, (some 70), 2, none⟩, ⟨72, none, 1, none⟩, ⟨78, none, 1, none⟩] 2 3 hc1390 hc1391 (by decide) hok1390 hok1391

def hc1387 : HCert := HCert.splitE 2 2 hc1388 hc1389
theorem hok1387 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨22, (some 22), 2, none⟩, ⟨70, (some 70), 2, none⟩, ⟨72, none, 1, none⟩, ⟨78, none, 1, none⟩] hc1387 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨22, (some 22), 2, none⟩, ⟨70, (some 70), 2, none⟩, ⟨72, none, 1, none⟩, ⟨78, none, 1, none⟩] 2 2 hc1388 hc1389 (by decide) hok1388 hok1389

def hc1385 : HCert := HCert.splitE 1 3 hc1386 hc1387
theorem hok1385 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 3, none⟩, ⟨22, (some 22), 2, none⟩, ⟨70, (some 70), 2, none⟩, ⟨72, none, 1, none⟩, ⟨78, none, 1, none⟩] hc1385 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 3, none⟩, ⟨22, (some 22), 2, none⟩, ⟨70, (some 70), 2, none⟩, ⟨72, none, 1, none⟩, ⟨78, none, 1, none⟩] 1 3 hc1386 hc1387 (by decide) hok1386 hok1387

def hc1383 : HCert := HCert.splitE 1 2 hc1384 hc1385
theorem hok1383 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 2, none⟩, ⟨22, (some 22), 2, none⟩, ⟨70, (some 70), 2, none⟩, ⟨72, none, 1, none⟩, ⟨78, none, 1, none⟩] hc1383 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 2, none⟩, ⟨22, (some 22), 2, none⟩, ⟨70, (some 70), 2, none⟩, ⟨72, none, 1, none⟩, ⟨78, none, 1, none⟩] 1 2 hc1384 hc1385 (by decide) hok1384 hok1385

def hc1381 : HCert := HCert.splitE 0 3 hc1382 hc1383
theorem hok1381 : checkH holes [⟨2, (some 2), 3, none⟩, ⟨4, (some 4), 2, none⟩, ⟨22, (some 22), 2, none⟩, ⟨70, (some 70), 2, none⟩, ⟨72, none, 1, none⟩, ⟨78, none, 1, none⟩] hc1381 = true :=
  @splitE_okH holes [⟨2, (some 2), 3, none⟩, ⟨4, (some 4), 2, none⟩, ⟨22, (some 22), 2, none⟩, ⟨70, (some 70), 2, none⟩, ⟨72, none, 1, none⟩, ⟨78, none, 1, none⟩] 0 3 hc1382 hc1383 (by decide) hok1382 hok1383

def hc1379 : HCert := HCert.splitE 0 2 hc1380 hc1381
theorem hok1379 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨22, (some 22), 2, none⟩, ⟨70, (some 70), 2, none⟩, ⟨72, none, 1, none⟩, ⟨78, none, 1, none⟩] hc1379 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨22, (some 22), 2, none⟩, ⟨70, (some 70), 2, none⟩, ⟨72, none, 1, none⟩, ⟨78, none, 1, none⟩] 0 2 hc1380 hc1381 (by decide) hok1380 hok1381

def hc1377 : HCert := HCert.splitE 1 1 hc1378 hc1379
theorem hok1377 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 2, none⟩, ⟨70, (some 70), 2, none⟩, ⟨72, none, 1, none⟩, ⟨78, none, 1, none⟩] hc1377 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 2, none⟩, ⟨70, (some 70), 2, none⟩, ⟨72, none, 1, none⟩, ⟨78, none, 1, none⟩] 1 1 hc1378 hc1379 (by decide) hok1378 hok1379

def hc1375 : HCert := HCert.splitE 3 1 hc1376 hc1377
theorem hok1375 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 2, none⟩, ⟨70, (some 70), 1, none⟩, ⟨72, none, 1, none⟩, ⟨78, none, 1, none⟩] hc1375 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 2, none⟩, ⟨70, (some 70), 1, none⟩, ⟨72, none, 1, none⟩, ⟨78, none, 1, none⟩] 3 1 hc1376 hc1377 (by decide) hok1376 hok1377

def hc1373 : HCert := HCert.splitE 2 1 hc1374 hc1375
theorem hok1373 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨70, (some 70), 1, none⟩, ⟨72, none, 1, none⟩, ⟨78, none, 1, none⟩] hc1373 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨70, (some 70), 1, none⟩, ⟨72, none, 1, none⟩, ⟨78, none, 1, none⟩] 2 1 hc1374 hc1375 (by decide) hok1374 hok1375

def hc1371 : HCert := HCert.splitE 0 1 hc1372 hc1373
theorem hok1371 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨70, (some 70), 1, none⟩, ⟨72, none, 1, none⟩, ⟨78, none, 1, none⟩] hc1371 = true :=
  @splitE_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨70, (some 70), 1, none⟩, ⟨72, none, 1, none⟩, ⟨78, none, 1, none⟩] 0 1 hc1372 hc1373 (by decide) hok1372 hok1373

def hc1369 : HCert := HCert.splitP 5 77 hc1370 hc1371
theorem hok1369 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨70, (some 70), 1, none⟩, ⟨72, none, 1, none⟩, ⟨73, none, 1, none⟩] hc1369 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨70, (some 70), 1, none⟩, ⟨72, none, 1, none⟩, ⟨73, none, 1, none⟩] 5 77 hc1370 hc1371 (by decide) hok1370 hok1371

def hc1368 : HCert := HCert.tight 4 hc1369
theorem hok1368 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨70, (some 70), 1, none⟩, ⟨72, none, 1, none⟩, ⟨72, none, 1, none⟩] hc1368 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨70, (some 70), 1, none⟩, ⟨72, none, 1, none⟩, ⟨72, none, 1, none⟩] 4 hc1369 (by decide) hok1369

def hc1366 : HCert := HCert.splitP 4 71 hc1367 hc1368
theorem hok1366 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨70, (some 70), 1, none⟩, ⟨71, none, 1, none⟩, ⟨72, none, 1, none⟩] hc1366 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨70, (some 70), 1, none⟩, ⟨71, none, 1, none⟩, ⟨72, none, 1, none⟩] 4 71 hc1367 hc1368 (by decide) hok1367 hok1368

def hc1365 : HCert := HCert.tight 4 hc1366
theorem hok1365 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨70, (some 70), 1, none⟩, ⟨71, none, 1, none⟩, ⟨25, none, 1, none⟩] hc1365 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨70, (some 70), 1, none⟩, ⟨71, none, 1, none⟩, ⟨25, none, 1, none⟩] 4 hc1366 (by decide) hok1366

def hc1364 : HCert := HCert.tight 3 hc1365
theorem hok1364 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨70, (some 70), 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] hc1364 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨70, (some 70), 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] 3 hc1365 (by decide) hok1365

def hc1539 : HCert := HCert.splitE 3 6 hc1540 hc1541
theorem hok1539 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨72, (some 72), 6, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] hc1539 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨72, (some 72), 6, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] 3 6 hc1540 hc1541 (by decide) hok1540 hok1541

def hc1537 : HCert := HCert.splitE 2 7 hc1538 hc1539
theorem hok1537 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 7, none⟩, ⟨72, (some 72), 6, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] hc1537 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 7, none⟩, ⟨72, (some 72), 6, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] 2 7 hc1538 hc1539 (by decide) hok1538 hok1539

def hc1535 : HCert := HCert.splitE 2 6 hc1536 hc1537
theorem hok1535 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 6, none⟩, ⟨72, (some 72), 6, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] hc1535 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 6, none⟩, ⟨72, (some 72), 6, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] 2 6 hc1536 hc1537 (by decide) hok1536 hok1537

def hc1533 : HCert := HCert.splitE 1 7 hc1534 hc1535
theorem hok1533 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 7, none⟩, ⟨22, (some 22), 6, none⟩, ⟨72, (some 72), 6, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] hc1533 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 7, none⟩, ⟨22, (some 22), 6, none⟩, ⟨72, (some 72), 6, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] 1 7 hc1534 hc1535 (by decide) hok1534 hok1535

def hc1531 : HCert := HCert.splitE 1 6 hc1532 hc1533
theorem hok1531 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 6, none⟩, ⟨22, (some 22), 6, none⟩, ⟨72, (some 72), 6, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] hc1531 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 6, none⟩, ⟨22, (some 22), 6, none⟩, ⟨72, (some 72), 6, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] 1 6 hc1532 hc1533 (by decide) hok1532 hok1533

def hc1529 : HCert := HCert.splitE 0 7 hc1530 hc1531
theorem hok1529 : checkH holes [⟨2, (some 2), 7, none⟩, ⟨4, (some 4), 6, none⟩, ⟨22, (some 22), 6, none⟩, ⟨72, (some 72), 6, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] hc1529 = true :=
  @splitE_okH holes [⟨2, (some 2), 7, none⟩, ⟨4, (some 4), 6, none⟩, ⟨22, (some 22), 6, none⟩, ⟨72, (some 72), 6, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] 0 7 hc1530 hc1531 (by decide) hok1530 hok1531

def hc1527 : HCert := HCert.splitE 0 6 hc1528 hc1529
theorem hok1527 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 6, none⟩, ⟨22, (some 22), 6, none⟩, ⟨72, (some 72), 6, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] hc1527 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 6, none⟩, ⟨22, (some 22), 6, none⟩, ⟨72, (some 72), 6, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] 0 6 hc1528 hc1529 (by decide) hok1528 hok1529

def hc1525 : HCert := HCert.splitE 3 5 hc1526 hc1527
theorem hok1525 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 6, none⟩, ⟨22, (some 22), 6, none⟩, ⟨72, (some 72), 5, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] hc1525 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 6, none⟩, ⟨22, (some 22), 6, none⟩, ⟨72, (some 72), 5, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] 3 5 hc1526 hc1527 (by decide) hok1526 hok1527

def hc1523 : HCert := HCert.splitE 1 5 hc1524 hc1525
theorem hok1523 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨22, (some 22), 6, none⟩, ⟨72, (some 72), 5, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] hc1523 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨22, (some 22), 6, none⟩, ⟨72, (some 72), 5, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] 1 5 hc1524 hc1525 (by decide) hok1524 hok1525

def hc1521 : HCert := HCert.splitE 3 4 hc1522 hc1523
theorem hok1521 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨22, (some 22), 6, none⟩, ⟨72, (some 72), 4, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] hc1521 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨22, (some 22), 6, none⟩, ⟨72, (some 72), 4, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] 3 4 hc1522 hc1523 (by decide) hok1522 hok1523

def hc1519 : HCert := HCert.splitE 2 5 hc1520 hc1521
theorem hok1519 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨22, (some 22), 5, none⟩, ⟨72, (some 72), 4, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] hc1519 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨22, (some 22), 5, none⟩, ⟨72, (some 72), 4, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] 2 5 hc1520 hc1521 (by decide) hok1520 hok1521

def hc1517 : HCert := HCert.splitE 2 4 hc1518 hc1519
theorem hok1517 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨22, (some 22), 4, none⟩, ⟨72, (some 72), 4, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] hc1517 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨22, (some 22), 4, none⟩, ⟨72, (some 72), 4, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] 2 4 hc1518 hc1519 (by decide) hok1518 hok1519

def hc1515 : HCert := HCert.splitE 1 4 hc1516 hc1517
theorem hok1515 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 4, none⟩, ⟨22, (some 22), 4, none⟩, ⟨72, (some 72), 4, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] hc1515 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 4, none⟩, ⟨22, (some 22), 4, none⟩, ⟨72, (some 72), 4, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] 1 4 hc1516 hc1517 (by decide) hok1516 hok1517

def hc1513 : HCert := HCert.splitE 0 5 hc1514 hc1515
theorem hok1513 : checkH holes [⟨2, (some 2), 5, none⟩, ⟨4, (some 4), 4, none⟩, ⟨22, (some 22), 4, none⟩, ⟨72, (some 72), 4, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] hc1513 = true :=
  @splitE_okH holes [⟨2, (some 2), 5, none⟩, ⟨4, (some 4), 4, none⟩, ⟨22, (some 22), 4, none⟩, ⟨72, (some 72), 4, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] 0 5 hc1514 hc1515 (by decide) hok1514 hok1515

def hc1511 : HCert := HCert.splitE 0 4 hc1512 hc1513
theorem hok1511 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨22, (some 22), 4, none⟩, ⟨72, (some 72), 4, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] hc1511 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨22, (some 22), 4, none⟩, ⟨72, (some 72), 4, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] 0 4 hc1512 hc1513 (by decide) hok1512 hok1513

def hc1509 : HCert := HCert.splitE 3 3 hc1510 hc1511
theorem hok1509 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨22, (some 22), 4, none⟩, ⟨72, (some 72), 3, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] hc1509 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨22, (some 22), 4, none⟩, ⟨72, (some 72), 3, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] 3 3 hc1510 hc1511 (by decide) hok1510 hok1511

def hc1507 : HCert := HCert.splitE 3 2 hc1508 hc1509
theorem hok1507 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨22, (some 22), 4, none⟩, ⟨72, (some 72), 2, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] hc1507 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨22, (some 22), 4, none⟩, ⟨72, (some 72), 2, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] 3 2 hc1508 hc1509 (by decide) hok1508 hok1509

def hc1505 : HCert := HCert.splitE 2 3 hc1506 hc1507
theorem hok1505 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨22, (some 22), 3, none⟩, ⟨72, (some 72), 2, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] hc1505 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨22, (some 22), 3, none⟩, ⟨72, (some 72), 2, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] 2 3 hc1506 hc1507 (by decide) hok1506 hok1507

def hc1503 : HCert := HCert.splitE 2 2 hc1504 hc1505
theorem hok1503 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨22, (some 22), 2, none⟩, ⟨72, (some 72), 2, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] hc1503 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨22, (some 22), 2, none⟩, ⟨72, (some 72), 2, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] 2 2 hc1504 hc1505 (by decide) hok1504 hok1505

def hc1501 : HCert := HCert.splitE 1 3 hc1502 hc1503
theorem hok1501 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 3, none⟩, ⟨22, (some 22), 2, none⟩, ⟨72, (some 72), 2, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] hc1501 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 3, none⟩, ⟨22, (some 22), 2, none⟩, ⟨72, (some 72), 2, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] 1 3 hc1502 hc1503 (by decide) hok1502 hok1503

def hc1499 : HCert := HCert.splitE 1 2 hc1500 hc1501
theorem hok1499 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 2, none⟩, ⟨22, (some 22), 2, none⟩, ⟨72, (some 72), 2, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] hc1499 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 2, none⟩, ⟨22, (some 22), 2, none⟩, ⟨72, (some 72), 2, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] 1 2 hc1500 hc1501 (by decide) hok1500 hok1501

def hc1497 : HCert := HCert.splitE 0 3 hc1498 hc1499
theorem hok1497 : checkH holes [⟨2, (some 2), 3, none⟩, ⟨4, (some 4), 2, none⟩, ⟨22, (some 22), 2, none⟩, ⟨72, (some 72), 2, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] hc1497 = true :=
  @splitE_okH holes [⟨2, (some 2), 3, none⟩, ⟨4, (some 4), 2, none⟩, ⟨22, (some 22), 2, none⟩, ⟨72, (some 72), 2, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] 0 3 hc1498 hc1499 (by decide) hok1498 hok1499

def hc1495 : HCert := HCert.splitE 0 2 hc1496 hc1497
theorem hok1495 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨22, (some 22), 2, none⟩, ⟨72, (some 72), 2, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] hc1495 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨22, (some 22), 2, none⟩, ⟨72, (some 72), 2, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] 0 2 hc1496 hc1497 (by decide) hok1496 hok1497

def hc1493 : HCert := HCert.splitE 3 1 hc1494 hc1495
theorem hok1493 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨22, (some 22), 2, none⟩, ⟨72, (some 72), 1, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] hc1493 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨22, (some 22), 2, none⟩, ⟨72, (some 72), 1, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] 3 1 hc1494 hc1495 (by decide) hok1494 hok1495

def hc1491 : HCert := HCert.splitE 1 1 hc1492 hc1493
theorem hok1491 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 2, none⟩, ⟨72, (some 72), 1, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] hc1491 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 2, none⟩, ⟨72, (some 72), 1, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] 1 1 hc1492 hc1493 (by decide) hok1492 hok1493

def hc1489 : HCert := HCert.splitE 2 1 hc1490 hc1491
theorem hok1489 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] hc1489 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] 2 1 hc1490 hc1491 (by decide) hok1490 hok1491

def hc1487 : HCert := HCert.splitE 0 1 hc1488 hc1489
theorem hok1487 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] hc1487 = true :=
  @splitE_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨78, none, 1, none⟩, ⟨82, none, 1, none⟩] 0 1 hc1488 hc1489 (by decide) hok1488 hok1489

def hc1485 : HCert := HCert.splitP 5 81 hc1486 hc1487
theorem hok1485 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨78, none, 1, none⟩, ⟨79, none, 1, none⟩] hc1485 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨78, none, 1, none⟩, ⟨79, none, 1, none⟩] 5 81 hc1486 hc1487 (by decide) hok1486 hok1487

def hc1484 : HCert := HCert.tight 4 hc1485
theorem hok1484 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨78, none, 1, none⟩, ⟨74, none, 1, none⟩] hc1484 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨78, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 hc1485 (by decide) hok1485

def hc1482 : HCert := HCert.splitP 4 77 hc1483 hc1484
theorem hok1482 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨73, none, 1, none⟩, ⟨74, none, 1, none⟩] hc1482 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨73, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 77 hc1483 hc1484 (by decide) hok1483 hok1484

def hc1481 : HCert := HCert.tight 4 hc1482
theorem hok1481 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨73, none, 1, none⟩, ⟨25, none, 1, none⟩] hc1481 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨73, none, 1, none⟩, ⟨25, none, 1, none⟩] 4 hc1482 (by decide) hok1482

def hc1480 : HCert := HCert.tight 3 hc1481
theorem hok1480 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] hc1480 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] 3 hc1481 (by decide) hok1481

def hc1546 : HCert := HCert.tight 4 hc1547
theorem hok1546 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨78, (some 78), 1, none⟩, ⟨79, none, 1, none⟩, ⟨25, none, 1, none⟩] hc1546 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨78, (some 78), 1, none⟩, ⟨79, none, 1, none⟩, ⟨25, none, 1, none⟩] 4 hc1547 (by decide) hok1547

def hc1545 : HCert := HCert.tight 3 hc1546
theorem hok1545 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨78, (some 78), 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] hc1545 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨78, (some 78), 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] 3 hc1546 (by decide) hok1546

def hc1552 : HCert := HCert.tight 4 hc1553
theorem hok1552 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨82, (some 82), 1, none⟩, ⟨83, none, 1, none⟩, ⟨25, none, 1, none⟩] hc1552 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨82, (some 82), 1, none⟩, ⟨83, none, 1, none⟩, ⟨25, none, 1, none⟩] 4 hc1553 (by decide) hok1553

def hc1551 : HCert := HCert.tight 3 hc1552
theorem hok1551 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨82, (some 82), 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] hc1551 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨82, (some 82), 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] 3 hc1552 (by decide) hok1552

def hc1558 : HCert := HCert.tight 4 hc1559
theorem hok1558 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨88, (some 88), 1, none⟩, ⟨89, none, 1, none⟩, ⟨25, none, 1, none⟩] hc1558 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨88, (some 88), 1, none⟩, ⟨89, none, 1, none⟩, ⟨25, none, 1, none⟩] 4 hc1559 (by decide) hok1559

def hc1557 : HCert := HCert.tight 3 hc1558
theorem hok1557 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨88, (some 88), 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] hc1557 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨88, (some 88), 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] 3 hc1558 (by decide) hok1558

def hc1564 : HCert := HCert.tight 4 hc1565
theorem hok1564 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨96, (some 96), 1, none⟩, ⟨97, none, 1, none⟩, ⟨25, none, 1, none⟩] hc1564 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨96, (some 96), 1, none⟩, ⟨97, none, 1, none⟩, ⟨25, none, 1, none⟩] 4 hc1565 (by decide) hok1565

def hc1563 : HCert := HCert.tight 3 hc1564
theorem hok1563 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨96, (some 96), 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] hc1563 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨96, (some 96), 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] 3 hc1564 (by decide) hok1564

def hc1562 : HCert := HCert.splitP 3 96 hc1563 hc1566
theorem hok1562 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨96, none, 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] hc1562 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨96, none, 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] 3 96 hc1563 hc1566 (by decide) hok1563 hok1566

def hc1560 : HCert := HCert.splitP 3 95 hc1561 hc1562
theorem hok1560 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨89, none, 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] hc1560 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨89, none, 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] 3 95 hc1561 hc1562 (by decide) hok1561 hok1562

def hc1556 : HCert := HCert.splitP 3 88 hc1557 hc1560
theorem hok1556 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨88, none, 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] hc1556 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨88, none, 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] 3 88 hc1557 hc1560 (by decide) hok1557 hok1560

def hc1554 : HCert := HCert.splitP 3 87 hc1555 hc1556
theorem hok1554 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨83, none, 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] hc1554 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨83, none, 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] 3 87 hc1555 hc1556 (by decide) hok1555 hok1556

def hc1550 : HCert := HCert.splitP 3 82 hc1551 hc1554
theorem hok1550 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨82, none, 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] hc1550 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨82, none, 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] 3 82 hc1551 hc1554 (by decide) hok1551 hok1554

def hc1548 : HCert := HCert.splitP 3 81 hc1549 hc1550
theorem hok1548 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨79, none, 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] hc1548 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨79, none, 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] 3 81 hc1549 hc1550 (by decide) hok1549 hok1550

def hc1544 : HCert := HCert.splitP 3 78 hc1545 hc1548
theorem hok1544 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨78, none, 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] hc1544 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨78, none, 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] 3 78 hc1545 hc1548 (by decide) hok1545 hok1548

def hc1542 : HCert := HCert.splitP 3 77 hc1543 hc1544
theorem hok1542 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨73, none, 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] hc1542 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨73, none, 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] 3 77 hc1543 hc1544 (by decide) hok1543 hok1544

def hc1479 : HCert := HCert.splitP 3 72 hc1480 hc1542
theorem hok1479 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨72, none, 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] hc1479 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨72, none, 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] 3 72 hc1480 hc1542 (by decide) hok1480 hok1542

def hc1477 : HCert := HCert.splitP 3 71 hc1478 hc1479
theorem hok1477 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨71, none, 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] hc1477 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨71, none, 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] 3 71 hc1478 hc1479 (by decide) hok1478 hok1479

def hc1363 : HCert := HCert.splitP 3 70 hc1364 hc1477
theorem hok1363 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨70, none, 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] hc1363 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨70, none, 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] 3 70 hc1364 hc1477 (by decide) hok1364 hok1477

def hc1361 : HCert := HCert.splitP 3 69 hc1362 hc1363
theorem hok1361 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨67, none, 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] hc1361 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨67, none, 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] 3 69 hc1362 hc1363 (by decide) hok1362 hok1363

def hc1357 : HCert := HCert.splitP 3 66 hc1358 hc1361
theorem hok1357 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨66, none, 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] hc1357 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨66, none, 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] 3 66 hc1358 hc1361 (by decide) hok1358 hok1361

def hc1355 : HCert := HCert.splitP 3 65 hc1356 hc1357
theorem hok1355 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨61, none, 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] hc1355 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨61, none, 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] 3 65 hc1356 hc1357 (by decide) hok1356 hok1357

def hc1351 : HCert := HCert.splitP 3 60 hc1352 hc1355
theorem hok1351 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨60, none, 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] hc1351 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨60, none, 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] 3 60 hc1352 hc1355 (by decide) hok1352 hok1355

def hc1349 : HCert := HCert.splitP 3 59 hc1350 hc1351
theorem hok1349 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨59, none, 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] hc1349 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨59, none, 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] 3 59 hc1350 hc1351 (by decide) hok1350 hok1351

def hc1345 : HCert := HCert.splitP 3 58 hc1346 hc1349
theorem hok1345 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨58, none, 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] hc1345 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨58, none, 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] 3 58 hc1346 hc1349 (by decide) hok1346 hok1349

def hc1343 : HCert := HCert.splitP 3 57 hc1344 hc1345
theorem hok1343 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨53, none, 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] hc1343 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨53, none, 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] 3 57 hc1344 hc1345 (by decide) hok1344 hok1345

def hc1339 : HCert := HCert.splitP 3 52 hc1340 hc1343
theorem hok1339 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨52, none, 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] hc1339 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨52, none, 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] 3 52 hc1340 hc1343 (by decide) hok1340 hok1343

def hc1337 : HCert := HCert.splitP 3 51 hc1338 hc1339
theorem hok1337 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨47, none, 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] hc1337 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨47, none, 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] 3 51 hc1338 hc1339 (by decide) hok1338 hok1339

def hc1335 : HCert := HCert.splitP 3 46 hc1336 hc1337
theorem hok1335 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨46, none, 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] hc1335 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨46, none, 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] 3 46 hc1336 hc1337 (by decide) hok1336 hok1337

def hc1333 : HCert := HCert.splitP 3 45 hc1334 hc1335
theorem hok1333 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨43, none, 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] hc1333 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨43, none, 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] 3 45 hc1334 hc1335 (by decide) hok1334 hok1335

def hc1331 : HCert := HCert.splitP 3 42 hc1332 hc1333
theorem hok1331 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨42, none, 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] hc1331 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨42, none, 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] 3 42 hc1332 hc1333 (by decide) hok1332 hok1333

def hc1329 : HCert := HCert.splitP 3 41 hc1330 hc1331
theorem hok1329 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨41, none, 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] hc1329 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨41, none, 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] 3 41 hc1330 hc1331 (by decide) hok1330 hok1331

def hc1327 : HCert := HCert.splitP 3 40 hc1328 hc1329
theorem hok1327 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨40, none, 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] hc1327 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨40, none, 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] 3 40 hc1328 hc1329 (by decide) hok1328 hok1329

def hc1325 : HCert := HCert.splitP 3 39 hc1326 hc1327
theorem hok1325 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨37, none, 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] hc1325 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨37, none, 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] 3 39 hc1326 hc1327 (by decide) hok1326 hok1327

def hc1323 : HCert := HCert.splitP 3 36 hc1324 hc1325
theorem hok1323 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨36, none, 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] hc1323 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨36, none, 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] 3 36 hc1324 hc1325 (by decide) hok1324 hok1325

def hc1321 : HCert := HCert.splitP 3 35 hc1322 hc1323
theorem hok1321 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨31, none, 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] hc1321 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨31, none, 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] 3 35 hc1322 hc1323 (by decide) hok1322 hok1323

def hc1319 : HCert := HCert.splitP 3 30 hc1320 hc1321
theorem hok1319 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨30, none, 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] hc1319 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨30, none, 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] 3 30 hc1320 hc1321 (by decide) hok1320 hok1321

def hc1317 : HCert := HCert.splitP 3 29 hc1318 hc1319
theorem hok1317 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨29, none, 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] hc1317 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨29, none, 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] 3 29 hc1318 hc1319 (by decide) hok1318 hok1319

def hc1315 : HCert := HCert.splitP 3 28 hc1316 hc1317
theorem hok1315 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨28, none, 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] hc1315 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨28, none, 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] 3 28 hc1316 hc1317 (by decide) hok1316 hok1317

def hc1313 : HCert := HCert.splitP 3 27 hc1314 hc1315
theorem hok1313 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨23, none, 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] hc1313 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨23, none, 1, none⟩, ⟨24, none, 1, none⟩, ⟨25, none, 1, none⟩] 3 27 hc1314 hc1315 (by decide) hok1314 hok1315

def hc1312 : HCert := HCert.tight 4 hc1313
theorem hok1312 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨23, none, 1, none⟩, ⟨24, none, 1, none⟩, ⟨8, none, 1, none⟩] hc1312 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨23, none, 1, none⟩, ⟨24, none, 1, none⟩, ⟨8, none, 1, none⟩] 4 hc1313 (by decide) hok1313

def hc1311 : HCert := HCert.tight 3 hc1312
theorem hok1311 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨23, none, 1, none⟩, ⟨7, none, 1, none⟩, ⟨8, none, 1, none⟩] hc1311 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨23, none, 1, none⟩, ⟨7, none, 1, none⟩, ⟨8, none, 1, none⟩] 3 hc1312 (by decide) hok1312

def hc1310 : HCert := HCert.tight 2 hc1311
theorem hok1310 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨6, none, 1, none⟩, ⟨7, none, 1, none⟩, ⟨8, none, 1, none⟩] hc1310 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨6, none, 1, none⟩, ⟨7, none, 1, none⟩, ⟨8, none, 1, none⟩] 2 hc1311 (by decide) hok1311

def hc1577 : HCert := HCert.tight 4 hc1578
theorem hok1577 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨31, none, 1, none⟩, ⟨31, none, 1, none⟩] hc1577 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨31, none, 1, none⟩, ⟨31, none, 1, none⟩] 4 hc1578 (by decide) hok1578

def hc1576 : HCert := HCert.tight 3 hc1577
theorem hok1576 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨30, none, 1, none⟩, ⟨31, none, 1, none⟩] hc1576 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨30, none, 1, none⟩, ⟨31, none, 1, none⟩] 3 hc1577 (by decide) hok1577

def hc1583 : HCert := HCert.tight 4 hc1584
theorem hok1583 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨37, none, 1, none⟩, ⟨31, none, 1, none⟩] hc1583 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨37, none, 1, none⟩, ⟨31, none, 1, none⟩] 4 hc1584 (by decide) hok1584

def hc1582 : HCert := HCert.tight 3 hc1583
theorem hok1582 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨30, none, 1, none⟩, ⟨31, none, 1, none⟩] hc1582 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨30, none, 1, none⟩, ⟨31, none, 1, none⟩] 3 hc1583 (by decide) hok1583

def hc1589 : HCert := HCert.tight 4 hc1590
theorem hok1589 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨40, (some 40), 1, none⟩, ⟨41, none, 1, none⟩, ⟨31, none, 1, none⟩] hc1589 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨40, (some 40), 1, none⟩, ⟨41, none, 1, none⟩, ⟨31, none, 1, none⟩] 4 hc1590 (by decide) hok1590

def hc1588 : HCert := HCert.tight 3 hc1589
theorem hok1588 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨40, (some 40), 1, none⟩, ⟨30, none, 1, none⟩, ⟨31, none, 1, none⟩] hc1588 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨40, (some 40), 1, none⟩, ⟨30, none, 1, none⟩, ⟨31, none, 1, none⟩] 3 hc1589 (by decide) hok1589

def hc1685 : HCert := HCert.splitP 4 176 hc1686 hc1687
theorem hok1685 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨42, (some 42), 8, none⟩, ⟨172, (some 180), 1, none⟩, ⟨178, none, 1, none⟩] hc1685 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨42, (some 42), 8, none⟩, ⟨172, (some 180), 1, none⟩, ⟨178, none, 1, none⟩] 4 176 hc1686 hc1687 (by decide) hok1686 hok1687

def hc1684 : HCert := HCert.splitP 4 180 hc1685 hc1688
theorem hok1684 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨42, (some 42), 8, none⟩, ⟨172, (some 182), 1, none⟩, ⟨178, none, 1, none⟩] hc1684 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨42, (some 42), 8, none⟩, ⟨172, (some 182), 1, none⟩, ⟨178, none, 1, none⟩] 4 180 hc1685 hc1688 (by decide) hok1685 hok1688

def hc1683 : HCert := HCert.splitP 4 182 hc1684 hc1689
theorem hok1683 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨42, (some 42), 8, none⟩, ⟨172, (some 192), 1, none⟩, ⟨178, none, 1, none⟩] hc1683 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨42, (some 42), 8, none⟩, ⟨172, (some 192), 1, none⟩, ⟨178, none, 1, none⟩] 4 182 hc1684 hc1689 (by decide) hok1684 hok1689

def hc1681 : HCert := HCert.splitP 5 177 hc1682 hc1683
theorem hok1681 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨42, (some 42), 8, none⟩, ⟨172, (some 192), 1, none⟩, ⟨173, none, 1, none⟩] hc1681 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨42, (some 42), 8, none⟩, ⟨172, (some 192), 1, none⟩, ⟨173, none, 1, none⟩] 5 177 hc1682 hc1683 (by decide) hok1682 hok1683

def hc1680 : HCert := HCert.tight 4 hc1681
theorem hok1680 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨42, (some 42), 8, none⟩, ⟨172, (some 192), 1, none⟩, ⟨172, none, 1, none⟩] hc1680 = true :=
  @tight_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨42, (some 42), 8, none⟩, ⟨172, (some 192), 1, none⟩, ⟨172, none, 1, none⟩] 4 hc1681 (by decide) hok1681

def hc1678 : HCert := HCert.splitP 4 171 hc1679 hc1680
theorem hok1678 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨42, (some 42), 8, none⟩, ⟨171, (some 192), 1, none⟩, ⟨172, none, 1, none⟩] hc1678 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨42, (some 42), 8, none⟩, ⟨171, (some 192), 1, none⟩, ⟨172, none, 1, none⟩] 4 171 hc1679 hc1680 (by decide) hok1679 hok1680

def hc1677 : HCert := HCert.tight 4 hc1678
theorem hok1677 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨42, (some 42), 8, none⟩, ⟨171, (some 192), 1, none⟩, ⟨150, none, 1, none⟩] hc1677 = true :=
  @tight_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨42, (some 42), 8, none⟩, ⟨171, (some 192), 1, none⟩, ⟨150, none, 1, none⟩] 4 hc1678 (by decide) hok1678

def hc1675 : HCert := HCert.splitP 4 170 hc1676 hc1677
theorem hok1675 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨42, (some 42), 8, none⟩, ⟨148, (some 192), 1, none⟩, ⟨150, none, 1, none⟩] hc1675 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨42, (some 42), 8, none⟩, ⟨148, (some 192), 1, none⟩, ⟨150, none, 1, none⟩] 4 170 hc1676 hc1677 (by decide) hok1676 hok1677

def hc1673 : HCert := HCert.splitP 5 149 hc1674 hc1675
theorem hok1673 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨42, (some 42), 8, none⟩, ⟨148, (some 192), 1, none⟩, ⟨149, none, 1, none⟩] hc1673 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨42, (some 42), 8, none⟩, ⟨148, (some 192), 1, none⟩, ⟨149, none, 1, none⟩] 5 149 hc1674 hc1675 (by decide) hok1674 hok1675

def hc1672 : HCert := HCert.tight 4 hc1673
theorem hok1672 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨42, (some 42), 8, none⟩, ⟨148, (some 192), 1, none⟩, ⟨146, none, 1, none⟩] hc1672 = true :=
  @tight_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨42, (some 42), 8, none⟩, ⟨148, (some 192), 1, none⟩, ⟨146, none, 1, none⟩] 4 hc1673 (by decide) hok1673

def hc1670 : HCert := HCert.splitP 4 147 hc1671 hc1672
theorem hok1670 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨42, (some 42), 8, none⟩, ⟨145, (some 192), 1, none⟩, ⟨146, none, 1, none⟩] hc1670 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨42, (some 42), 8, none⟩, ⟨145, (some 192), 1, none⟩, ⟨146, none, 1, none⟩] 4 147 hc1671 hc1672 (by decide) hok1671 hok1672

def hc1669 : HCert := HCert.tight 4 hc1670
theorem hok1669 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨42, (some 42), 8, none⟩, ⟨145, (some 192), 1, none⟩, ⟨100, none, 1, none⟩] hc1669 = true :=
  @tight_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨42, (some 42), 8, none⟩, ⟨145, (some 192), 1, none⟩, ⟨100, none, 1, none⟩] 4 hc1670 (by decide) hok1670

def hc1667 : HCert := HCert.splitP 4 144 hc1668 hc1669
theorem hok1667 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨42, (some 42), 8, none⟩, ⟨96, (some 192), 1, none⟩, ⟨100, none, 1, none⟩] hc1667 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨42, (some 42), 8, none⟩, ⟨96, (some 192), 1, none⟩, ⟨100, none, 1, none⟩] 4 144 hc1668 hc1669 (by decide) hok1668 hok1669

def hc1666 : HCert := HCert.splitP 4 192 hc1667 hc1690
theorem hok1666 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨42, (some 42), 8, none⟩, ⟨96, (some 193), 1, none⟩, ⟨100, none, 1, none⟩] hc1666 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨42, (some 42), 8, none⟩, ⟨96, (some 193), 1, none⟩, ⟨100, none, 1, none⟩] 4 192 hc1667 hc1690 (by decide) hok1667 hok1690

def hc1665 : HCert := HCert.splitP 4 193 hc1666 hc1691
theorem hok1665 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨42, (some 42), 8, none⟩, ⟨96, none, 1, none⟩, ⟨100, none, 1, none⟩] hc1665 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨42, (some 42), 8, none⟩, ⟨96, none, 1, none⟩, ⟨100, none, 1, none⟩] 4 193 hc1666 hc1691 (by decide) hok1666 hok1691

def hc1663 : HCert := HCert.splitP 5 99 hc1664 hc1665
theorem hok1663 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨42, (some 42), 8, none⟩, ⟨96, none, 1, none⟩, ⟨97, none, 1, none⟩] hc1663 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨42, (some 42), 8, none⟩, ⟨96, none, 1, none⟩, ⟨97, none, 1, none⟩] 5 99 hc1664 hc1665 (by decide) hok1664 hok1665

def hc1662 : HCert := HCert.tight 4 hc1663
theorem hok1662 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨42, (some 42), 8, none⟩, ⟨96, none, 1, none⟩, ⟨95, none, 1, none⟩] hc1662 = true :=
  @tight_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨42, (some 42), 8, none⟩, ⟨96, none, 1, none⟩, ⟨95, none, 1, none⟩] 4 hc1663 (by decide) hok1663

def hc1660 : HCert := HCert.splitP 4 95 hc1661 hc1662
theorem hok1660 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨42, (some 42), 8, none⟩, ⟨94, none, 1, none⟩, ⟨95, none, 1, none⟩] hc1660 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨42, (some 42), 8, none⟩, ⟨94, none, 1, none⟩, ⟨95, none, 1, none⟩] 4 95 hc1661 hc1662 (by decide) hok1661 hok1662

def hc1659 : HCert := HCert.tight 4 hc1660
theorem hok1659 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨42, (some 42), 8, none⟩, ⟨94, none, 1, none⟩, ⟨52, none, 1, none⟩] hc1659 = true :=
  @tight_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨42, (some 42), 8, none⟩, ⟨94, none, 1, none⟩, ⟨52, none, 1, none⟩] 4 hc1660 (by decide) hok1660

def hc1657 : HCert := HCert.splitP 4 93 hc1658 hc1659
theorem hok1657 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨42, (some 42), 8, none⟩, ⟨46, none, 1, none⟩, ⟨52, none, 1, none⟩] hc1657 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨42, (some 42), 8, none⟩, ⟨46, none, 1, none⟩, ⟨52, none, 1, none⟩] 4 93 hc1658 hc1659 (by decide) hok1658 hok1659

def hc1655 : HCert := HCert.splitE 3 7 hc1656 hc1657
theorem hok1655 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨42, (some 42), 7, none⟩, ⟨46, none, 1, none⟩, ⟨52, none, 1, none⟩] hc1655 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨42, (some 42), 7, none⟩, ⟨46, none, 1, none⟩, ⟨52, none, 1, none⟩] 3 7 hc1656 hc1657 (by decide) hok1656 hok1657

def hc1653 : HCert := HCert.splitE 3 6 hc1654 hc1655
theorem hok1653 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨42, (some 42), 6, none⟩, ⟨46, none, 1, none⟩, ⟨52, none, 1, none⟩] hc1653 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 8, none⟩, ⟨42, (some 42), 6, none⟩, ⟨46, none, 1, none⟩, ⟨52, none, 1, none⟩] 3 6 hc1654 hc1655 (by decide) hok1654 hok1655

def hc1651 : HCert := HCert.splitE 2 7 hc1652 hc1653
theorem hok1651 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 7, none⟩, ⟨42, (some 42), 6, none⟩, ⟨46, none, 1, none⟩, ⟨52, none, 1, none⟩] hc1651 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 7, none⟩, ⟨42, (some 42), 6, none⟩, ⟨46, none, 1, none⟩, ⟨52, none, 1, none⟩] 2 7 hc1652 hc1653 (by decide) hok1652 hok1653

def hc1649 : HCert := HCert.splitE 2 6 hc1650 hc1651
theorem hok1649 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 6, none⟩, ⟨42, (some 42), 6, none⟩, ⟨46, none, 1, none⟩, ⟨52, none, 1, none⟩] hc1649 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨28, (some 28), 6, none⟩, ⟨42, (some 42), 6, none⟩, ⟨46, none, 1, none⟩, ⟨52, none, 1, none⟩] 2 6 hc1650 hc1651 (by decide) hok1650 hok1651

def hc1647 : HCert := HCert.splitE 1 7 hc1648 hc1649
theorem hok1647 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 7, none⟩, ⟨28, (some 28), 6, none⟩, ⟨42, (some 42), 6, none⟩, ⟨46, none, 1, none⟩, ⟨52, none, 1, none⟩] hc1647 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 7, none⟩, ⟨28, (some 28), 6, none⟩, ⟨42, (some 42), 6, none⟩, ⟨46, none, 1, none⟩, ⟨52, none, 1, none⟩] 1 7 hc1648 hc1649 (by decide) hok1648 hok1649

def hc1645 : HCert := HCert.splitE 1 6 hc1646 hc1647
theorem hok1645 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 6, none⟩, ⟨28, (some 28), 6, none⟩, ⟨42, (some 42), 6, none⟩, ⟨46, none, 1, none⟩, ⟨52, none, 1, none⟩] hc1645 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 6, none⟩, ⟨28, (some 28), 6, none⟩, ⟨42, (some 42), 6, none⟩, ⟨46, none, 1, none⟩, ⟨52, none, 1, none⟩] 1 6 hc1646 hc1647 (by decide) hok1646 hok1647

def hc1643 : HCert := HCert.splitE 0 7 hc1644 hc1645
theorem hok1643 : checkH holes [⟨2, (some 2), 7, none⟩, ⟨4, (some 4), 6, none⟩, ⟨28, (some 28), 6, none⟩, ⟨42, (some 42), 6, none⟩, ⟨46, none, 1, none⟩, ⟨52, none, 1, none⟩] hc1643 = true :=
  @splitE_okH holes [⟨2, (some 2), 7, none⟩, ⟨4, (some 4), 6, none⟩, ⟨28, (some 28), 6, none⟩, ⟨42, (some 42), 6, none⟩, ⟨46, none, 1, none⟩, ⟨52, none, 1, none⟩] 0 7 hc1644 hc1645 (by decide) hok1644 hok1645

def hc1641 : HCert := HCert.splitE 0 6 hc1642 hc1643
theorem hok1641 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 6, none⟩, ⟨28, (some 28), 6, none⟩, ⟨42, (some 42), 6, none⟩, ⟨46, none, 1, none⟩, ⟨52, none, 1, none⟩] hc1641 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 6, none⟩, ⟨28, (some 28), 6, none⟩, ⟨42, (some 42), 6, none⟩, ⟨46, none, 1, none⟩, ⟨52, none, 1, none⟩] 0 6 hc1642 hc1643 (by decide) hok1642 hok1643

def hc1639 : HCert := HCert.splitE 2 5 hc1640 hc1641
theorem hok1639 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 6, none⟩, ⟨28, (some 28), 5, none⟩, ⟨42, (some 42), 6, none⟩, ⟨46, none, 1, none⟩, ⟨52, none, 1, none⟩] hc1639 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 6, none⟩, ⟨28, (some 28), 5, none⟩, ⟨42, (some 42), 6, none⟩, ⟨46, none, 1, none⟩, ⟨52, none, 1, none⟩] 2 5 hc1640 hc1641 (by decide) hok1640 hok1641

def hc1637 : HCert := HCert.splitE 1 5 hc1638 hc1639
theorem hok1637 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨28, (some 28), 5, none⟩, ⟨42, (some 42), 6, none⟩, ⟨46, none, 1, none⟩, ⟨52, none, 1, none⟩] hc1637 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨28, (some 28), 5, none⟩, ⟨42, (some 42), 6, none⟩, ⟨46, none, 1, none⟩, ⟨52, none, 1, none⟩] 1 5 hc1638 hc1639 (by decide) hok1638 hok1639

def hc1635 : HCert := HCert.splitE 3 5 hc1636 hc1637
theorem hok1635 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨28, (some 28), 5, none⟩, ⟨42, (some 42), 5, none⟩, ⟨46, none, 1, none⟩, ⟨52, none, 1, none⟩] hc1635 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨28, (some 28), 5, none⟩, ⟨42, (some 42), 5, none⟩, ⟨46, none, 1, none⟩, ⟨52, none, 1, none⟩] 3 5 hc1636 hc1637 (by decide) hok1636 hok1637

def hc1633 : HCert := HCert.splitE 3 4 hc1634 hc1635
theorem hok1633 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨28, (some 28), 5, none⟩, ⟨42, (some 42), 4, none⟩, ⟨46, none, 1, none⟩, ⟨52, none, 1, none⟩] hc1633 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨28, (some 28), 5, none⟩, ⟨42, (some 42), 4, none⟩, ⟨46, none, 1, none⟩, ⟨52, none, 1, none⟩] 3 4 hc1634 hc1635 (by decide) hok1634 hok1635

def hc1631 : HCert := HCert.splitE 2 4 hc1632 hc1633
theorem hok1631 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨28, (some 28), 4, none⟩, ⟨42, (some 42), 4, none⟩, ⟨46, none, 1, none⟩, ⟨52, none, 1, none⟩] hc1631 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨28, (some 28), 4, none⟩, ⟨42, (some 42), 4, none⟩, ⟨46, none, 1, none⟩, ⟨52, none, 1, none⟩] 2 4 hc1632 hc1633 (by decide) hok1632 hok1633

def hc1629 : HCert := HCert.splitE 1 4 hc1630 hc1631
theorem hok1629 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 4, none⟩, ⟨28, (some 28), 4, none⟩, ⟨42, (some 42), 4, none⟩, ⟨46, none, 1, none⟩, ⟨52, none, 1, none⟩] hc1629 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 4, none⟩, ⟨28, (some 28), 4, none⟩, ⟨42, (some 42), 4, none⟩, ⟨46, none, 1, none⟩, ⟨52, none, 1, none⟩] 1 4 hc1630 hc1631 (by decide) hok1630 hok1631

def hc1627 : HCert := HCert.splitE 0 5 hc1628 hc1629
theorem hok1627 : checkH holes [⟨2, (some 2), 5, none⟩, ⟨4, (some 4), 4, none⟩, ⟨28, (some 28), 4, none⟩, ⟨42, (some 42), 4, none⟩, ⟨46, none, 1, none⟩, ⟨52, none, 1, none⟩] hc1627 = true :=
  @splitE_okH holes [⟨2, (some 2), 5, none⟩, ⟨4, (some 4), 4, none⟩, ⟨28, (some 28), 4, none⟩, ⟨42, (some 42), 4, none⟩, ⟨46, none, 1, none⟩, ⟨52, none, 1, none⟩] 0 5 hc1628 hc1629 (by decide) hok1628 hok1629

def hc1625 : HCert := HCert.splitE 0 4 hc1626 hc1627
theorem hok1625 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨28, (some 28), 4, none⟩, ⟨42, (some 42), 4, none⟩, ⟨46, none, 1, none⟩, ⟨52, none, 1, none⟩] hc1625 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨28, (some 28), 4, none⟩, ⟨42, (some 42), 4, none⟩, ⟨46, none, 1, none⟩, ⟨52, none, 1, none⟩] 0 4 hc1626 hc1627 (by decide) hok1626 hok1627

def hc1623 : HCert := HCert.splitE 3 3 hc1624 hc1625
theorem hok1623 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨28, (some 28), 4, none⟩, ⟨42, (some 42), 3, none⟩, ⟨46, none, 1, none⟩, ⟨52, none, 1, none⟩] hc1623 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨28, (some 28), 4, none⟩, ⟨42, (some 42), 3, none⟩, ⟨46, none, 1, none⟩, ⟨52, none, 1, none⟩] 3 3 hc1624 hc1625 (by decide) hok1624 hok1625

def hc1621 : HCert := HCert.splitE 3 2 hc1622 hc1623
theorem hok1621 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨28, (some 28), 4, none⟩, ⟨42, (some 42), 2, none⟩, ⟨46, none, 1, none⟩, ⟨52, none, 1, none⟩] hc1621 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨28, (some 28), 4, none⟩, ⟨42, (some 42), 2, none⟩, ⟨46, none, 1, none⟩, ⟨52, none, 1, none⟩] 3 2 hc1622 hc1623 (by decide) hok1622 hok1623

def hc1619 : HCert := HCert.splitE 2 3 hc1620 hc1621
theorem hok1619 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨28, (some 28), 3, none⟩, ⟨42, (some 42), 2, none⟩, ⟨46, none, 1, none⟩, ⟨52, none, 1, none⟩] hc1619 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨28, (some 28), 3, none⟩, ⟨42, (some 42), 2, none⟩, ⟨46, none, 1, none⟩, ⟨52, none, 1, none⟩] 2 3 hc1620 hc1621 (by decide) hok1620 hok1621

def hc1617 : HCert := HCert.splitE 2 2 hc1618 hc1619
theorem hok1617 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨28, (some 28), 2, none⟩, ⟨42, (some 42), 2, none⟩, ⟨46, none, 1, none⟩, ⟨52, none, 1, none⟩] hc1617 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨28, (some 28), 2, none⟩, ⟨42, (some 42), 2, none⟩, ⟨46, none, 1, none⟩, ⟨52, none, 1, none⟩] 2 2 hc1618 hc1619 (by decide) hok1618 hok1619

def hc1615 : HCert := HCert.splitE 1 3 hc1616 hc1617
theorem hok1615 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 3, none⟩, ⟨28, (some 28), 2, none⟩, ⟨42, (some 42), 2, none⟩, ⟨46, none, 1, none⟩, ⟨52, none, 1, none⟩] hc1615 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 3, none⟩, ⟨28, (some 28), 2, none⟩, ⟨42, (some 42), 2, none⟩, ⟨46, none, 1, none⟩, ⟨52, none, 1, none⟩] 1 3 hc1616 hc1617 (by decide) hok1616 hok1617

def hc1613 : HCert := HCert.splitE 1 2 hc1614 hc1615
theorem hok1613 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 2, none⟩, ⟨28, (some 28), 2, none⟩, ⟨42, (some 42), 2, none⟩, ⟨46, none, 1, none⟩, ⟨52, none, 1, none⟩] hc1613 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 2, none⟩, ⟨28, (some 28), 2, none⟩, ⟨42, (some 42), 2, none⟩, ⟨46, none, 1, none⟩, ⟨52, none, 1, none⟩] 1 2 hc1614 hc1615 (by decide) hok1614 hok1615

def hc1611 : HCert := HCert.splitE 0 3 hc1612 hc1613
theorem hok1611 : checkH holes [⟨2, (some 2), 3, none⟩, ⟨4, (some 4), 2, none⟩, ⟨28, (some 28), 2, none⟩, ⟨42, (some 42), 2, none⟩, ⟨46, none, 1, none⟩, ⟨52, none, 1, none⟩] hc1611 = true :=
  @splitE_okH holes [⟨2, (some 2), 3, none⟩, ⟨4, (some 4), 2, none⟩, ⟨28, (some 28), 2, none⟩, ⟨42, (some 42), 2, none⟩, ⟨46, none, 1, none⟩, ⟨52, none, 1, none⟩] 0 3 hc1612 hc1613 (by decide) hok1612 hok1613

def hc1609 : HCert := HCert.splitE 0 2 hc1610 hc1611
theorem hok1609 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨28, (some 28), 2, none⟩, ⟨42, (some 42), 2, none⟩, ⟨46, none, 1, none⟩, ⟨52, none, 1, none⟩] hc1609 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨28, (some 28), 2, none⟩, ⟨42, (some 42), 2, none⟩, ⟨46, none, 1, none⟩, ⟨52, none, 1, none⟩] 0 2 hc1610 hc1611 (by decide) hok1610 hok1611

def hc1607 : HCert := HCert.splitE 2 1 hc1608 hc1609
theorem hok1607 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨28, (some 28), 1, none⟩, ⟨42, (some 42), 2, none⟩, ⟨46, none, 1, none⟩, ⟨52, none, 1, none⟩] hc1607 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨28, (some 28), 1, none⟩, ⟨42, (some 42), 2, none⟩, ⟨46, none, 1, none⟩, ⟨52, none, 1, none⟩] 2 1 hc1608 hc1609 (by decide) hok1608 hok1609

def hc1605 : HCert := HCert.splitE 1 1 hc1606 hc1607
theorem hok1605 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨42, (some 42), 2, none⟩, ⟨46, none, 1, none⟩, ⟨52, none, 1, none⟩] hc1605 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨42, (some 42), 2, none⟩, ⟨46, none, 1, none⟩, ⟨52, none, 1, none⟩] 1 1 hc1606 hc1607 (by decide) hok1606 hok1607

def hc1603 : HCert := HCert.splitE 3 1 hc1604 hc1605
theorem hok1603 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨42, (some 42), 1, none⟩, ⟨46, none, 1, none⟩, ⟨52, none, 1, none⟩] hc1603 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨42, (some 42), 1, none⟩, ⟨46, none, 1, none⟩, ⟨52, none, 1, none⟩] 3 1 hc1604 hc1605 (by decide) hok1604 hok1605

def hc1601 : HCert := HCert.splitE 0 1 hc1602 hc1603
theorem hok1601 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨42, (some 42), 1, none⟩, ⟨46, none, 1, none⟩, ⟨52, none, 1, none⟩] hc1601 = true :=
  @splitE_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨42, (some 42), 1, none⟩, ⟨46, none, 1, none⟩, ⟨52, none, 1, none⟩] 0 1 hc1602 hc1603 (by decide) hok1602 hok1603

def hc1599 : HCert := HCert.splitP 5 51 hc1600 hc1601
theorem hok1599 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨42, (some 42), 1, none⟩, ⟨46, none, 1, none⟩, ⟨47, none, 1, none⟩] hc1599 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨42, (some 42), 1, none⟩, ⟨46, none, 1, none⟩, ⟨47, none, 1, none⟩] 5 51 hc1600 hc1601 (by decide) hok1600 hok1601

def hc1598 : HCert := HCert.tight 4 hc1599
theorem hok1598 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨42, (some 42), 1, none⟩, ⟨46, none, 1, none⟩, ⟨44, none, 1, none⟩] hc1598 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨42, (some 42), 1, none⟩, ⟨46, none, 1, none⟩, ⟨44, none, 1, none⟩] 4 hc1599 (by decide) hok1599

def hc1596 : HCert := HCert.splitP 4 45 hc1597 hc1598
theorem hok1596 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨42, (some 42), 1, none⟩, ⟨43, none, 1, none⟩, ⟨44, none, 1, none⟩] hc1596 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨42, (some 42), 1, none⟩, ⟨43, none, 1, none⟩, ⟨44, none, 1, none⟩] 4 45 hc1597 hc1598 (by decide) hok1597 hok1598

def hc1595 : HCert := HCert.tight 4 hc1596
theorem hok1595 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨42, (some 42), 1, none⟩, ⟨43, none, 1, none⟩, ⟨31, none, 1, none⟩] hc1595 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨42, (some 42), 1, none⟩, ⟨43, none, 1, none⟩, ⟨31, none, 1, none⟩] 4 hc1596 (by decide) hok1596

def hc1594 : HCert := HCert.tight 3 hc1595
theorem hok1594 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨42, (some 42), 1, none⟩, ⟨30, none, 1, none⟩, ⟨31, none, 1, none⟩] hc1594 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨42, (some 42), 1, none⟩, ⟨30, none, 1, none⟩, ⟨31, none, 1, none⟩] 3 hc1595 (by decide) hok1595

def hc1696 : HCert := HCert.tight 4 hc1697
theorem hok1696 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨46, (some 46), 1, none⟩, ⟨47, none, 1, none⟩, ⟨31, none, 1, none⟩] hc1696 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨46, (some 46), 1, none⟩, ⟨47, none, 1, none⟩, ⟨31, none, 1, none⟩] 4 hc1697 (by decide) hok1697

def hc1695 : HCert := HCert.tight 3 hc1696
theorem hok1695 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨46, (some 46), 1, none⟩, ⟨30, none, 1, none⟩, ⟨31, none, 1, none⟩] hc1695 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨46, (some 46), 1, none⟩, ⟨30, none, 1, none⟩, ⟨31, none, 1, none⟩] 3 hc1696 (by decide) hok1696

def hc1702 : HCert := HCert.tight 4 hc1703
theorem hok1702 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨53, none, 1, none⟩, ⟨31, none, 1, none⟩] hc1702 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨53, none, 1, none⟩, ⟨31, none, 1, none⟩] 4 hc1703 (by decide) hok1703

def hc1701 : HCert := HCert.tight 3 hc1702
theorem hok1701 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨30, none, 1, none⟩, ⟨31, none, 1, none⟩] hc1701 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨30, none, 1, none⟩, ⟨31, none, 1, none⟩] 3 hc1702 (by decide) hok1702

def hc1762 : HCert := HCert.splitE 1 6 hc1763 hc1764
theorem hok1762 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 6, none⟩, ⟨28, (some 28), 6, none⟩, ⟨60, (some 60), 6, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] hc1762 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 6, none⟩, ⟨28, (some 28), 6, none⟩, ⟨60, (some 60), 6, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] 1 6 hc1763 hc1764 (by decide) hok1763 hok1764

def hc1760 : HCert := HCert.splitE 0 7 hc1761 hc1762
theorem hok1760 : checkH holes [⟨2, (some 2), 7, none⟩, ⟨4, (some 4), 6, none⟩, ⟨28, (some 28), 6, none⟩, ⟨60, (some 60), 6, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] hc1760 = true :=
  @splitE_okH holes [⟨2, (some 2), 7, none⟩, ⟨4, (some 4), 6, none⟩, ⟨28, (some 28), 6, none⟩, ⟨60, (some 60), 6, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] 0 7 hc1761 hc1762 (by decide) hok1761 hok1762

def hc1758 : HCert := HCert.splitE 0 6 hc1759 hc1760
theorem hok1758 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 6, none⟩, ⟨28, (some 28), 6, none⟩, ⟨60, (some 60), 6, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] hc1758 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 6, none⟩, ⟨28, (some 28), 6, none⟩, ⟨60, (some 60), 6, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] 0 6 hc1759 hc1760 (by decide) hok1759 hok1760

def hc1756 : HCert := HCert.splitE 3 5 hc1757 hc1758
theorem hok1756 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 6, none⟩, ⟨28, (some 28), 6, none⟩, ⟨60, (some 60), 5, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] hc1756 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 6, none⟩, ⟨28, (some 28), 6, none⟩, ⟨60, (some 60), 5, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] 3 5 hc1757 hc1758 (by decide) hok1757 hok1758

def hc1754 : HCert := HCert.splitE 2 5 hc1755 hc1756
theorem hok1754 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 6, none⟩, ⟨28, (some 28), 5, none⟩, ⟨60, (some 60), 5, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] hc1754 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 6, none⟩, ⟨28, (some 28), 5, none⟩, ⟨60, (some 60), 5, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] 2 5 hc1755 hc1756 (by decide) hok1755 hok1756

def hc1752 : HCert := HCert.splitE 1 5 hc1753 hc1754
theorem hok1752 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨28, (some 28), 5, none⟩, ⟨60, (some 60), 5, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] hc1752 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨28, (some 28), 5, none⟩, ⟨60, (some 60), 5, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] 1 5 hc1753 hc1754 (by decide) hok1753 hok1754

def hc1750 : HCert := HCert.splitE 3 4 hc1751 hc1752
theorem hok1750 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨28, (some 28), 5, none⟩, ⟨60, (some 60), 4, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] hc1750 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨28, (some 28), 5, none⟩, ⟨60, (some 60), 4, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] 3 4 hc1751 hc1752 (by decide) hok1751 hok1752

def hc1748 : HCert := HCert.splitE 2 4 hc1749 hc1750
theorem hok1748 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨28, (some 28), 4, none⟩, ⟨60, (some 60), 4, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] hc1748 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨28, (some 28), 4, none⟩, ⟨60, (some 60), 4, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] 2 4 hc1749 hc1750 (by decide) hok1749 hok1750

def hc1746 : HCert := HCert.splitE 1 4 hc1747 hc1748
theorem hok1746 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 4, none⟩, ⟨28, (some 28), 4, none⟩, ⟨60, (some 60), 4, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] hc1746 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 4, none⟩, ⟨28, (some 28), 4, none⟩, ⟨60, (some 60), 4, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] 1 4 hc1747 hc1748 (by decide) hok1747 hok1748

def hc1744 : HCert := HCert.splitE 0 5 hc1745 hc1746
theorem hok1744 : checkH holes [⟨2, (some 2), 5, none⟩, ⟨4, (some 4), 4, none⟩, ⟨28, (some 28), 4, none⟩, ⟨60, (some 60), 4, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] hc1744 = true :=
  @splitE_okH holes [⟨2, (some 2), 5, none⟩, ⟨4, (some 4), 4, none⟩, ⟨28, (some 28), 4, none⟩, ⟨60, (some 60), 4, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] 0 5 hc1745 hc1746 (by decide) hok1745 hok1746

def hc1742 : HCert := HCert.splitE 0 4 hc1743 hc1744
theorem hok1742 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨28, (some 28), 4, none⟩, ⟨60, (some 60), 4, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] hc1742 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨28, (some 28), 4, none⟩, ⟨60, (some 60), 4, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] 0 4 hc1743 hc1744 (by decide) hok1743 hok1744

def hc1740 : HCert := HCert.splitE 3 3 hc1741 hc1742
theorem hok1740 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨28, (some 28), 4, none⟩, ⟨60, (some 60), 3, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] hc1740 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨28, (some 28), 4, none⟩, ⟨60, (some 60), 3, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] 3 3 hc1741 hc1742 (by decide) hok1741 hok1742

def hc1738 : HCert := HCert.splitE 3 2 hc1739 hc1740
theorem hok1738 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨28, (some 28), 4, none⟩, ⟨60, (some 60), 2, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] hc1738 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨28, (some 28), 4, none⟩, ⟨60, (some 60), 2, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] 3 2 hc1739 hc1740 (by decide) hok1739 hok1740

def hc1736 : HCert := HCert.splitE 2 3 hc1737 hc1738
theorem hok1736 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨28, (some 28), 3, none⟩, ⟨60, (some 60), 2, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] hc1736 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨28, (some 28), 3, none⟩, ⟨60, (some 60), 2, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] 2 3 hc1737 hc1738 (by decide) hok1737 hok1738

def hc1734 : HCert := HCert.splitE 2 2 hc1735 hc1736
theorem hok1734 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨28, (some 28), 2, none⟩, ⟨60, (some 60), 2, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] hc1734 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨28, (some 28), 2, none⟩, ⟨60, (some 60), 2, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] 2 2 hc1735 hc1736 (by decide) hok1735 hok1736

def hc1732 : HCert := HCert.splitE 1 3 hc1733 hc1734
theorem hok1732 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 3, none⟩, ⟨28, (some 28), 2, none⟩, ⟨60, (some 60), 2, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] hc1732 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 3, none⟩, ⟨28, (some 28), 2, none⟩, ⟨60, (some 60), 2, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] 1 3 hc1733 hc1734 (by decide) hok1733 hok1734

def hc1730 : HCert := HCert.splitE 1 2 hc1731 hc1732
theorem hok1730 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 2, none⟩, ⟨28, (some 28), 2, none⟩, ⟨60, (some 60), 2, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] hc1730 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 2, none⟩, ⟨28, (some 28), 2, none⟩, ⟨60, (some 60), 2, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] 1 2 hc1731 hc1732 (by decide) hok1731 hok1732

def hc1728 : HCert := HCert.splitE 0 3 hc1729 hc1730
theorem hok1728 : checkH holes [⟨2, (some 2), 3, none⟩, ⟨4, (some 4), 2, none⟩, ⟨28, (some 28), 2, none⟩, ⟨60, (some 60), 2, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] hc1728 = true :=
  @splitE_okH holes [⟨2, (some 2), 3, none⟩, ⟨4, (some 4), 2, none⟩, ⟨28, (some 28), 2, none⟩, ⟨60, (some 60), 2, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] 0 3 hc1729 hc1730 (by decide) hok1729 hok1730

def hc1726 : HCert := HCert.splitE 0 2 hc1727 hc1728
theorem hok1726 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨28, (some 28), 2, none⟩, ⟨60, (some 60), 2, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] hc1726 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨28, (some 28), 2, none⟩, ⟨60, (some 60), 2, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] 0 2 hc1727 hc1728 (by decide) hok1727 hok1728

def hc1724 : HCert := HCert.splitE 3 1 hc1725 hc1726
theorem hok1724 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨28, (some 28), 2, none⟩, ⟨60, (some 60), 1, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] hc1724 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨28, (some 28), 2, none⟩, ⟨60, (some 60), 1, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] 3 1 hc1725 hc1726 (by decide) hok1725 hok1726

def hc1722 : HCert := HCert.splitE 2 1 hc1723 hc1724
theorem hok1722 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨28, (some 28), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] hc1722 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨28, (some 28), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] 2 1 hc1723 hc1724 (by decide) hok1723 hok1724

def hc1720 : HCert := HCert.splitE 1 1 hc1721 hc1722
theorem hok1720 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] hc1720 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] 1 1 hc1721 hc1722 (by decide) hok1721 hok1722

def hc1718 : HCert := HCert.splitE 0 1 hc1719 hc1720
theorem hok1718 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] hc1718 = true :=
  @splitE_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] 0 1 hc1719 hc1720 (by decide) hok1719 hok1720

def hc1716 : HCert := HCert.splitP 5 69 hc1717 hc1718
theorem hok1716 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨66, none, 1, none⟩, ⟨67, none, 1, none⟩] hc1716 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨66, none, 1, none⟩, ⟨67, none, 1, none⟩] 5 69 hc1717 hc1718 (by decide) hok1717 hok1718

def hc1715 : HCert := HCert.tight 4 hc1716
theorem hok1715 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨66, none, 1, none⟩, ⟨62, none, 1, none⟩] hc1715 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨66, none, 1, none⟩, ⟨62, none, 1, none⟩] 4 hc1716 (by decide) hok1716

def hc1713 : HCert := HCert.splitP 4 65 hc1714 hc1715
theorem hok1713 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨61, none, 1, none⟩, ⟨62, none, 1, none⟩] hc1713 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨61, none, 1, none⟩, ⟨62, none, 1, none⟩] 4 65 hc1714 hc1715 (by decide) hok1714 hok1715

def hc1712 : HCert := HCert.tight 4 hc1713
theorem hok1712 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨61, none, 1, none⟩, ⟨31, none, 1, none⟩] hc1712 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨61, none, 1, none⟩, ⟨31, none, 1, none⟩] 4 hc1713 (by decide) hok1713

def hc1711 : HCert := HCert.tight 3 hc1712
theorem hok1711 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨30, none, 1, none⟩, ⟨31, none, 1, none⟩] hc1711 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨30, none, 1, none⟩, ⟨31, none, 1, none⟩] 3 hc1712 (by decide) hok1712

def hc1767 : HCert := HCert.splitP 3 66 hc1768 hc1769
theorem hok1767 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨66, none, 1, none⟩, ⟨30, none, 1, none⟩, ⟨31, none, 1, none⟩] hc1767 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨66, none, 1, none⟩, ⟨30, none, 1, none⟩, ⟨31, none, 1, none⟩] 3 66 hc1768 hc1769 (by decide) hok1768 hok1769

def hc1765 : HCert := HCert.splitP 3 65 hc1766 hc1767
theorem hok1765 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨61, none, 1, none⟩, ⟨30, none, 1, none⟩, ⟨31, none, 1, none⟩] hc1765 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨61, none, 1, none⟩, ⟨30, none, 1, none⟩, ⟨31, none, 1, none⟩] 3 65 hc1766 hc1767 (by decide) hok1766 hok1767

def hc1710 : HCert := HCert.splitP 3 60 hc1711 hc1765
theorem hok1710 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨60, none, 1, none⟩, ⟨30, none, 1, none⟩, ⟨31, none, 1, none⟩] hc1710 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨60, none, 1, none⟩, ⟨30, none, 1, none⟩, ⟨31, none, 1, none⟩] 3 60 hc1711 hc1765 (by decide) hok1711 hok1765

def hc1708 : HCert := HCert.splitP 3 59 hc1709 hc1710
theorem hok1708 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨59, none, 1, none⟩, ⟨30, none, 1, none⟩, ⟨31, none, 1, none⟩] hc1708 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨59, none, 1, none⟩, ⟨30, none, 1, none⟩, ⟨31, none, 1, none⟩] 3 59 hc1709 hc1710 (by decide) hok1709 hok1710

def hc1706 : HCert := HCert.splitP 3 58 hc1707 hc1708
theorem hok1706 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨58, none, 1, none⟩, ⟨30, none, 1, none⟩, ⟨31, none, 1, none⟩] hc1706 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨58, none, 1, none⟩, ⟨30, none, 1, none⟩, ⟨31, none, 1, none⟩] 3 58 hc1707 hc1708 (by decide) hok1707 hok1708

def hc1704 : HCert := HCert.splitP 3 57 hc1705 hc1706
theorem hok1704 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨53, none, 1, none⟩, ⟨30, none, 1, none⟩, ⟨31, none, 1, none⟩] hc1704 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨53, none, 1, none⟩, ⟨30, none, 1, none⟩, ⟨31, none, 1, none⟩] 3 57 hc1705 hc1706 (by decide) hok1705 hok1706

def hc1700 : HCert := HCert.splitP 3 52 hc1701 hc1704
theorem hok1700 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨52, none, 1, none⟩, ⟨30, none, 1, none⟩, ⟨31, none, 1, none⟩] hc1700 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨52, none, 1, none⟩, ⟨30, none, 1, none⟩, ⟨31, none, 1, none⟩] 3 52 hc1701 hc1704 (by decide) hok1701 hok1704

def hc1698 : HCert := HCert.splitP 3 51 hc1699 hc1700
theorem hok1698 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨47, none, 1, none⟩, ⟨30, none, 1, none⟩, ⟨31, none, 1, none⟩] hc1698 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨47, none, 1, none⟩, ⟨30, none, 1, none⟩, ⟨31, none, 1, none⟩] 3 51 hc1699 hc1700 (by decide) hok1699 hok1700

def hc1694 : HCert := HCert.splitP 3 46 hc1695 hc1698
theorem hok1694 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨46, none, 1, none⟩, ⟨30, none, 1, none⟩, ⟨31, none, 1, none⟩] hc1694 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨46, none, 1, none⟩, ⟨30, none, 1, none⟩, ⟨31, none, 1, none⟩] 3 46 hc1695 hc1698 (by decide) hok1695 hok1698

def hc1692 : HCert := HCert.splitP 3 45 hc1693 hc1694
theorem hok1692 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨43, none, 1, none⟩, ⟨30, none, 1, none⟩, ⟨31, none, 1, none⟩] hc1692 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨43, none, 1, none⟩, ⟨30, none, 1, none⟩, ⟨31, none, 1, none⟩] 3 45 hc1693 hc1694 (by decide) hok1693 hok1694

def hc1593 : HCert := HCert.splitP 3 42 hc1594 hc1692
theorem hok1593 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨42, none, 1, none⟩, ⟨30, none, 1, none⟩, ⟨31, none, 1, none⟩] hc1593 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨42, none, 1, none⟩, ⟨30, none, 1, none⟩, ⟨31, none, 1, none⟩] 3 42 hc1594 hc1692 (by decide) hok1594 hok1692

def hc1591 : HCert := HCert.splitP 3 41 hc1592 hc1593
theorem hok1591 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨41, none, 1, none⟩, ⟨30, none, 1, none⟩, ⟨31, none, 1, none⟩] hc1591 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨41, none, 1, none⟩, ⟨30, none, 1, none⟩, ⟨31, none, 1, none⟩] 3 41 hc1592 hc1593 (by decide) hok1592 hok1593

def hc1587 : HCert := HCert.splitP 3 40 hc1588 hc1591
theorem hok1587 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨40, none, 1, none⟩, ⟨30, none, 1, none⟩, ⟨31, none, 1, none⟩] hc1587 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨40, none, 1, none⟩, ⟨30, none, 1, none⟩, ⟨31, none, 1, none⟩] 3 40 hc1588 hc1591 (by decide) hok1588 hok1591

def hc1585 : HCert := HCert.splitP 3 39 hc1586 hc1587
theorem hok1585 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨37, none, 1, none⟩, ⟨30, none, 1, none⟩, ⟨31, none, 1, none⟩] hc1585 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨37, none, 1, none⟩, ⟨30, none, 1, none⟩, ⟨31, none, 1, none⟩] 3 39 hc1586 hc1587 (by decide) hok1586 hok1587

def hc1581 : HCert := HCert.splitP 3 36 hc1582 hc1585
theorem hok1581 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨36, none, 1, none⟩, ⟨30, none, 1, none⟩, ⟨31, none, 1, none⟩] hc1581 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨36, none, 1, none⟩, ⟨30, none, 1, none⟩, ⟨31, none, 1, none⟩] 3 36 hc1582 hc1585 (by decide) hok1582 hok1585

def hc1579 : HCert := HCert.splitP 3 35 hc1580 hc1581
theorem hok1579 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨31, none, 1, none⟩, ⟨30, none, 1, none⟩, ⟨31, none, 1, none⟩] hc1579 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨31, none, 1, none⟩, ⟨30, none, 1, none⟩, ⟨31, none, 1, none⟩] 3 35 hc1580 hc1581 (by decide) hok1580 hok1581

def hc1575 : HCert := HCert.splitP 3 30 hc1576 hc1579
theorem hok1575 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, none, 1, none⟩, ⟨30, none, 1, none⟩, ⟨31, none, 1, none⟩] hc1575 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, none, 1, none⟩, ⟨30, none, 1, none⟩, ⟨31, none, 1, none⟩] 3 30 hc1576 hc1579 (by decide) hok1576 hok1579

def hc1573 : HCert := HCert.splitP 3 29 hc1574 hc1575
theorem hok1573 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨29, none, 1, none⟩, ⟨30, none, 1, none⟩, ⟨31, none, 1, none⟩] hc1573 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨29, none, 1, none⟩, ⟨30, none, 1, none⟩, ⟨31, none, 1, none⟩] 3 29 hc1574 hc1575 (by decide) hok1574 hok1575

def hc1572 : HCert := HCert.tight 4 hc1573
theorem hok1572 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨29, none, 1, none⟩, ⟨30, none, 1, none⟩, ⟨8, none, 1, none⟩] hc1572 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨29, none, 1, none⟩, ⟨30, none, 1, none⟩, ⟨8, none, 1, none⟩] 4 hc1573 (by decide) hok1573

def hc1571 : HCert := HCert.tight 3 hc1572
theorem hok1571 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨29, none, 1, none⟩, ⟨7, none, 1, none⟩, ⟨8, none, 1, none⟩] hc1571 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨29, none, 1, none⟩, ⟨7, none, 1, none⟩, ⟨8, none, 1, none⟩] 3 hc1572 (by decide) hok1572

def hc1570 : HCert := HCert.tight 2 hc1571
theorem hok1570 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨6, none, 1, none⟩, ⟨7, none, 1, none⟩, ⟨8, none, 1, none⟩] hc1570 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨6, none, 1, none⟩, ⟨7, none, 1, none⟩, ⟨8, none, 1, none⟩] 2 hc1571 (by decide) hok1571

def hc1780 : HCert := HCert.tight 4 hc1781
theorem hok1780 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨37, none, 1, none⟩, ⟨33, none, 1, none⟩] hc1780 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨37, none, 1, none⟩, ⟨33, none, 1, none⟩] 4 hc1781 (by decide) hok1781

def hc1779 : HCert := HCert.tight 3 hc1780
theorem hok1779 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨32, none, 1, none⟩, ⟨33, none, 1, none⟩] hc1779 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨32, none, 1, none⟩, ⟨33, none, 1, none⟩] 3 hc1780 (by decide) hok1780

def hc1892 : HCert := HCert.splitP 5 14882 hc1893 hc1894
theorem hok1892 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨9922, (some 19842), 1, none⟩] hc1892 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨9922, (some 19842), 1, none⟩] 5 14882 hc1893 hc1894 (by decide) hok1893 hok1894

def hc1891 : HCert := HCert.splitP 5 19842 hc1892 hc1895
theorem hok1891 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨9922, (some 19845), 1, none⟩] hc1891 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨9922, (some 19845), 1, none⟩] 5 19842 hc1892 hc1895 (by decide) hok1892 hok1895

def hc1890 : HCert := HCert.splitP 5 19845 hc1891 hc1896
theorem hok1890 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨9922, none, 1, none⟩] hc1890 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨9922, none, 1, none⟩] 5 19845 hc1891 hc1896 (by decide) hok1891 hok1896

def hc1888 : HCert := HCert.splitP 5 9921 hc1889 hc1890
theorem hok1888 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨9914, none, 1, none⟩] hc1888 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨9914, none, 1, none⟩] 5 9921 hc1889 hc1890 (by decide) hok1889 hok1890

def hc1886 : HCert := HCert.splitP 5 9913 hc1887 hc1888
theorem hok1886 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨4956, none, 1, none⟩] hc1886 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨4956, none, 1, none⟩] 5 9913 hc1887 hc1888 (by decide) hok1887 hok1888

def hc1884 : HCert := HCert.splitP 5 4955 hc1885 hc1886
theorem hok1884 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨4954, none, 1, none⟩] hc1884 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨4954, none, 1, none⟩] 5 4955 hc1885 hc1886 (by decide) hok1885 hok1886

def hc1882 : HCert := HCert.splitP 5 4953 hc1883 hc1884
theorem hok1882 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨2476, none, 1, none⟩] hc1882 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨2476, none, 1, none⟩] 5 4953 hc1883 hc1884 (by decide) hok1883 hok1884

def hc1880 : HCert := HCert.splitP 5 2475 hc1881 hc1882
theorem hok1880 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨2474, none, 1, none⟩] hc1880 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨2474, none, 1, none⟩] 5 2475 hc1881 hc1882 (by decide) hok1881 hok1882

def hc1878 : HCert := HCert.splitP 5 2473 hc1879 hc1880
theorem hok1878 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨1236, none, 1, none⟩] hc1878 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨1236, none, 1, none⟩] 5 2473 hc1879 hc1880 (by decide) hok1879 hok1880

def hc1876 : HCert := HCert.splitP 5 1235 hc1877 hc1878
theorem hok1876 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨1234, none, 1, none⟩] hc1876 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨1234, none, 1, none⟩] 5 1235 hc1877 hc1878 (by decide) hok1877 hok1878

def hc1874 : HCert := HCert.splitP 5 1233 hc1875 hc1876
theorem hok1874 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨616, none, 1, none⟩] hc1874 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨616, none, 1, none⟩] 5 1233 hc1875 hc1876 (by decide) hok1875 hok1876

def hc1872 : HCert := HCert.splitP 5 615 hc1873 hc1874
theorem hok1872 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨614, none, 1, none⟩] hc1872 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨614, none, 1, none⟩] 5 615 hc1873 hc1874 (by decide) hok1873 hok1874

def hc1870 : HCert := HCert.splitP 5 613 hc1871 hc1872
theorem hok1870 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨306, none, 1, none⟩] hc1870 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨306, none, 1, none⟩] 5 613 hc1871 hc1872 (by decide) hok1871 hok1872

def hc1868 : HCert := HCert.splitP 5 305 hc1869 hc1870
theorem hok1868 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨298, none, 1, none⟩] hc1868 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨298, none, 1, none⟩] 5 305 hc1869 hc1870 (by decide) hok1869 hok1870

def hc1866 : HCert := HCert.splitP 5 297 hc1867 hc1868
theorem hok1866 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨148, none, 1, none⟩] hc1866 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨148, none, 1, none⟩] 5 297 hc1867 hc1868 (by decide) hok1867 hok1868

def hc1864 : HCert := HCert.splitP 5 147 hc1865 hc1866
theorem hok1864 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨142, none, 1, none⟩] hc1864 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨142, none, 1, none⟩] 5 147 hc1865 hc1866 (by decide) hok1865 hok1866

def hc1862 : HCert := HCert.splitP 5 141 hc1863 hc1864
theorem hok1862 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨70, none, 1, none⟩] hc1862 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨70, none, 1, none⟩] 5 141 hc1863 hc1864 (by decide) hok1863 hok1864

def hc1860 : HCert := HCert.splitE 4 7 hc1861 hc1862
theorem hok1860 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 7, none⟩, ⟨70, none, 1, none⟩] hc1860 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 7, none⟩, ⟨70, none, 1, none⟩] 4 7 hc1861 hc1862 (by decide) hok1861 hok1862

def hc1858 : HCert := HCert.splitE 4 6 hc1859 hc1860
theorem hok1858 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 6, none⟩, ⟨70, none, 1, none⟩] hc1858 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 6, none⟩, ⟨70, none, 1, none⟩] 4 6 hc1859 hc1860 (by decide) hok1859 hok1860

def hc1856 : HCert := HCert.splitE 4 5 hc1857 hc1858
theorem hok1856 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 5, none⟩, ⟨70, none, 1, none⟩] hc1856 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 5, none⟩, ⟨70, none, 1, none⟩] 4 5 hc1857 hc1858 (by decide) hok1857 hok1858

def hc1854 : HCert := HCert.splitE 4 4 hc1855 hc1856
theorem hok1854 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 4, none⟩, ⟨70, none, 1, none⟩] hc1854 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 4, none⟩, ⟨70, none, 1, none⟩] 4 4 hc1855 hc1856 (by decide) hok1855 hok1856

def hc1852 : HCert := HCert.splitE 4 3 hc1853 hc1854
theorem hok1852 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 3, none⟩, ⟨70, none, 1, none⟩] hc1852 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 3, none⟩, ⟨70, none, 1, none⟩] 4 3 hc1853 hc1854 (by decide) hok1853 hok1854

def hc1850 : HCert := HCert.splitE 4 2 hc1851 hc1852
theorem hok1850 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 2, none⟩, ⟨70, none, 1, none⟩] hc1850 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 2, none⟩, ⟨70, none, 1, none⟩] 4 2 hc1851 hc1852 (by decide) hok1851 hok1852

def hc1848 : HCert := HCert.splitE 4 1 hc1849 hc1850
theorem hok1848 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 1, none⟩, ⟨70, none, 1, none⟩] hc1848 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 1, none⟩, ⟨70, none, 1, none⟩] 4 1 hc1849 hc1850 (by decide) hok1849 hok1850

def hc1847 : HCert := HCert.splitP 4 66 hc1848 hc1897
theorem hok1847 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 69), 1, none⟩, ⟨70, none, 1, none⟩] hc1847 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 69), 1, none⟩, ⟨70, none, 1, none⟩] 4 66 hc1848 hc1897 (by decide) hok1848 hok1897

def hc1846 : HCert := HCert.splitP 4 69 hc1847 hc1898
theorem hok1846 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 72), 1, none⟩, ⟨70, none, 1, none⟩] hc1846 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 72), 1, none⟩, ⟨70, none, 1, none⟩] 4 69 hc1847 hc1898 (by decide) hok1847 hok1898

def hc1845 : HCert := HCert.splitP 4 72 hc1846 hc1899
theorem hok1845 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 74), 1, none⟩, ⟨70, none, 1, none⟩] hc1845 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 74), 1, none⟩, ⟨70, none, 1, none⟩] 4 72 hc1846 hc1899 (by decide) hok1846 hok1899

def hc1844 : HCert := HCert.splitP 4 74 hc1845 hc1900
theorem hok1844 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 82), 1, none⟩, ⟨70, none, 1, none⟩] hc1844 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 82), 1, none⟩, ⟨70, none, 1, none⟩] 4 74 hc1845 hc1900 (by decide) hok1845 hok1900

def hc1842 : HCert := HCert.splitP 5 69 hc1843 hc1844
theorem hok1842 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 82), 1, none⟩, ⟨67, none, 1, none⟩] hc1842 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 82), 1, none⟩, ⟨67, none, 1, none⟩] 5 69 hc1843 hc1844 (by decide) hok1843 hok1844

def hc1841 : HCert := HCert.tight 4 hc1842
theorem hok1841 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 82), 1, none⟩, ⟨64, none, 1, none⟩] hc1841 = true :=
  @tight_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 82), 1, none⟩, ⟨64, none, 1, none⟩] 4 hc1842 (by decide) hok1842

def hc1839 : HCert := HCert.splitP 4 65 hc1840 hc1841
theorem hok1839 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨63, (some 82), 1, none⟩, ⟨64, none, 1, none⟩] hc1839 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨63, (some 82), 1, none⟩, ⟨64, none, 1, none⟩] 4 65 hc1840 hc1841 (by decide) hok1840 hok1841

def hc1838 : HCert := HCert.tight 4 hc1839
theorem hok1838 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨63, (some 82), 1, none⟩, ⟨46, none, 1, none⟩] hc1838 = true :=
  @tight_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨63, (some 82), 1, none⟩, ⟨46, none, 1, none⟩] 4 hc1839 (by decide) hok1839

def hc1836 : HCert := HCert.splitP 4 62 hc1837 hc1838
theorem hok1836 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨42, (some 82), 1, none⟩, ⟨46, none, 1, none⟩] hc1836 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨42, (some 82), 1, none⟩, ⟨46, none, 1, none⟩] 4 62 hc1837 hc1838 (by decide) hok1837 hok1838

def hc1835 : HCert := HCert.splitP 4 82 hc1836 hc1901
theorem hok1835 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨42, (some 85), 1, none⟩, ⟨46, none, 1, none⟩] hc1835 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨42, (some 85), 1, none⟩, ⟨46, none, 1, none⟩] 4 82 hc1836 hc1901 (by decide) hok1836 hok1901

def hc1834 : HCert := HCert.splitP 4 85 hc1835 hc1902
theorem hok1834 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨42, none, 1, none⟩, ⟨46, none, 1, none⟩] hc1834 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 8, none⟩, ⟨42, none, 1, none⟩, ⟨46, none, 1, none⟩] 4 85 hc1835 hc1902 (by decide) hok1835 hok1902

def hc1832 : HCert := HCert.splitE 3 7 hc1833 hc1834
theorem hok1832 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 7, none⟩, ⟨42, none, 1, none⟩, ⟨46, none, 1, none⟩] hc1832 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 7, none⟩, ⟨42, none, 1, none⟩, ⟨46, none, 1, none⟩] 3 7 hc1833 hc1834 (by decide) hok1833 hok1834

def hc1830 : HCert := HCert.splitE 3 6 hc1831 hc1832
theorem hok1830 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 6, none⟩, ⟨42, none, 1, none⟩, ⟨46, none, 1, none⟩] hc1830 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨40, (some 40), 6, none⟩, ⟨42, none, 1, none⟩, ⟨46, none, 1, none⟩] 3 6 hc1831 hc1832 (by decide) hok1831 hok1832

def hc1967 : HCert := HCert.splitP 5 14882 hc1968 hc1969
theorem hok1967 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨9922, (some 19842), 1, none⟩] hc1967 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨9922, (some 19842), 1, none⟩] 5 14882 hc1968 hc1969 (by decide) hok1968 hok1969

def hc1966 : HCert := HCert.splitP 5 19842 hc1967 hc1970
theorem hok1966 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨9922, (some 19845), 1, none⟩] hc1966 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨9922, (some 19845), 1, none⟩] 5 19842 hc1967 hc1970 (by decide) hok1967 hok1970

def hc1965 : HCert := HCert.splitP 5 19845 hc1966 hc1971
theorem hok1965 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨9922, none, 1, none⟩] hc1965 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨9922, none, 1, none⟩] 5 19845 hc1966 hc1971 (by decide) hok1966 hok1971

def hc1963 : HCert := HCert.splitP 5 9921 hc1964 hc1965
theorem hok1963 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨9914, none, 1, none⟩] hc1963 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨9914, none, 1, none⟩] 5 9921 hc1964 hc1965 (by decide) hok1964 hok1965

def hc1961 : HCert := HCert.splitP 5 9913 hc1962 hc1963
theorem hok1961 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨4956, none, 1, none⟩] hc1961 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨4956, none, 1, none⟩] 5 9913 hc1962 hc1963 (by decide) hok1962 hok1963

def hc1959 : HCert := HCert.splitP 5 4955 hc1960 hc1961
theorem hok1959 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨4954, none, 1, none⟩] hc1959 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨4954, none, 1, none⟩] 5 4955 hc1960 hc1961 (by decide) hok1960 hok1961

def hc1957 : HCert := HCert.splitP 5 4953 hc1958 hc1959
theorem hok1957 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨2476, none, 1, none⟩] hc1957 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨2476, none, 1, none⟩] 5 4953 hc1958 hc1959 (by decide) hok1958 hok1959

def hc1955 : HCert := HCert.splitP 5 2475 hc1956 hc1957
theorem hok1955 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨2474, none, 1, none⟩] hc1955 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨2474, none, 1, none⟩] 5 2475 hc1956 hc1957 (by decide) hok1956 hok1957

def hc1953 : HCert := HCert.splitP 5 2473 hc1954 hc1955
theorem hok1953 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨1236, none, 1, none⟩] hc1953 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨1236, none, 1, none⟩] 5 2473 hc1954 hc1955 (by decide) hok1954 hok1955

def hc1951 : HCert := HCert.splitP 5 1235 hc1952 hc1953
theorem hok1951 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨1234, none, 1, none⟩] hc1951 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨1234, none, 1, none⟩] 5 1235 hc1952 hc1953 (by decide) hok1952 hok1953

def hc1949 : HCert := HCert.splitP 5 1233 hc1950 hc1951
theorem hok1949 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨616, none, 1, none⟩] hc1949 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨616, none, 1, none⟩] 5 1233 hc1950 hc1951 (by decide) hok1950 hok1951

def hc1947 : HCert := HCert.splitP 5 615 hc1948 hc1949
theorem hok1947 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨614, none, 1, none⟩] hc1947 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨614, none, 1, none⟩] 5 615 hc1948 hc1949 (by decide) hok1948 hok1949

def hc1945 : HCert := HCert.splitP 5 613 hc1946 hc1947
theorem hok1945 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨306, none, 1, none⟩] hc1945 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨306, none, 1, none⟩] 5 613 hc1946 hc1947 (by decide) hok1946 hok1947

def hc1943 : HCert := HCert.splitP 5 305 hc1944 hc1945
theorem hok1943 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨298, none, 1, none⟩] hc1943 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨298, none, 1, none⟩] 5 305 hc1944 hc1945 (by decide) hok1944 hok1945

def hc1941 : HCert := HCert.splitP 5 297 hc1942 hc1943
theorem hok1941 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨148, none, 1, none⟩] hc1941 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨148, none, 1, none⟩] 5 297 hc1942 hc1943 (by decide) hok1942 hok1943

def hc1939 : HCert := HCert.splitP 5 147 hc1940 hc1941
theorem hok1939 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨142, none, 1, none⟩] hc1939 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨142, none, 1, none⟩] 5 147 hc1940 hc1941 (by decide) hok1940 hok1941

def hc1937 : HCert := HCert.splitP 5 141 hc1938 hc1939
theorem hok1937 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨70, none, 1, none⟩] hc1937 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 8, none⟩, ⟨70, none, 1, none⟩] 5 141 hc1938 hc1939 (by decide) hok1938 hok1939

def hc1935 : HCert := HCert.splitE 4 7 hc1936 hc1937
theorem hok1935 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 7, none⟩, ⟨70, none, 1, none⟩] hc1935 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 7, none⟩, ⟨70, none, 1, none⟩] 4 7 hc1936 hc1937 (by decide) hok1936 hok1937

def hc1933 : HCert := HCert.splitE 4 6 hc1934 hc1935
theorem hok1933 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 6, none⟩, ⟨70, none, 1, none⟩] hc1933 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 6, none⟩, ⟨70, none, 1, none⟩] 4 6 hc1934 hc1935 (by decide) hok1934 hok1935

def hc1931 : HCert := HCert.splitE 4 5 hc1932 hc1933
theorem hok1931 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 5, none⟩, ⟨70, none, 1, none⟩] hc1931 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 5, none⟩, ⟨70, none, 1, none⟩] 4 5 hc1932 hc1933 (by decide) hok1932 hok1933

def hc1929 : HCert := HCert.splitE 4 4 hc1930 hc1931
theorem hok1929 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 4, none⟩, ⟨70, none, 1, none⟩] hc1929 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 4, none⟩, ⟨70, none, 1, none⟩] 4 4 hc1930 hc1931 (by decide) hok1930 hok1931

def hc1927 : HCert := HCert.splitE 4 3 hc1928 hc1929
theorem hok1927 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 3, none⟩, ⟨70, none, 1, none⟩] hc1927 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 3, none⟩, ⟨70, none, 1, none⟩] 4 3 hc1928 hc1929 (by decide) hok1928 hok1929

def hc1925 : HCert := HCert.splitE 4 2 hc1926 hc1927
theorem hok1925 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 2, none⟩, ⟨70, none, 1, none⟩] hc1925 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 2, none⟩, ⟨70, none, 1, none⟩] 4 2 hc1926 hc1927 (by decide) hok1926 hok1927

def hc1923 : HCert := HCert.splitE 4 1 hc1924 hc1925
theorem hok1923 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 1, none⟩, ⟨70, none, 1, none⟩] hc1923 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 66), 1, none⟩, ⟨70, none, 1, none⟩] 4 1 hc1924 hc1925 (by decide) hok1924 hok1925

def hc1922 : HCert := HCert.splitP 4 66 hc1923 hc1972
theorem hok1922 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 69), 1, none⟩, ⟨70, none, 1, none⟩] hc1922 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 69), 1, none⟩, ⟨70, none, 1, none⟩] 4 66 hc1923 hc1972 (by decide) hok1923 hok1972

def hc1921 : HCert := HCert.splitP 4 69 hc1922 hc1973
theorem hok1921 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 72), 1, none⟩, ⟨70, none, 1, none⟩] hc1921 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 72), 1, none⟩, ⟨70, none, 1, none⟩] 4 69 hc1922 hc1973 (by decide) hok1922 hok1973

def hc1920 : HCert := HCert.splitP 4 72 hc1921 hc1974
theorem hok1920 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 74), 1, none⟩, ⟨70, none, 1, none⟩] hc1920 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 74), 1, none⟩, ⟨70, none, 1, none⟩] 4 72 hc1921 hc1974 (by decide) hok1921 hok1974

def hc1919 : HCert := HCert.splitP 4 74 hc1920 hc1975
theorem hok1919 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 82), 1, none⟩, ⟨70, none, 1, none⟩] hc1919 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 82), 1, none⟩, ⟨70, none, 1, none⟩] 4 74 hc1920 hc1975 (by decide) hok1920 hok1975

def hc1917 : HCert := HCert.splitP 5 69 hc1918 hc1919
theorem hok1917 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 82), 1, none⟩, ⟨67, none, 1, none⟩] hc1917 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 82), 1, none⟩, ⟨67, none, 1, none⟩] 5 69 hc1918 hc1919 (by decide) hok1918 hok1919

def hc1916 : HCert := HCert.tight 4 hc1917
theorem hok1916 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 82), 1, none⟩, ⟨64, none, 1, none⟩] hc1916 = true :=
  @tight_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨66, (some 82), 1, none⟩, ⟨64, none, 1, none⟩] 4 hc1917 (by decide) hok1917

def hc1914 : HCert := HCert.splitP 4 65 hc1915 hc1916
theorem hok1914 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨63, (some 82), 1, none⟩, ⟨64, none, 1, none⟩] hc1914 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨63, (some 82), 1, none⟩, ⟨64, none, 1, none⟩] 4 65 hc1915 hc1916 (by decide) hok1915 hok1916

def hc1913 : HCert := HCert.tight 4 hc1914
theorem hok1913 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨63, (some 82), 1, none⟩, ⟨46, none, 1, none⟩] hc1913 = true :=
  @tight_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨63, (some 82), 1, none⟩, ⟨46, none, 1, none⟩] 4 hc1914 (by decide) hok1914

def hc1911 : HCert := HCert.splitP 4 62 hc1912 hc1913
theorem hok1911 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨42, (some 82), 1, none⟩, ⟨46, none, 1, none⟩] hc1911 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨42, (some 82), 1, none⟩, ⟨46, none, 1, none⟩] 4 62 hc1912 hc1913 (by decide) hok1912 hok1913

def hc1910 : HCert := HCert.splitP 4 82 hc1911 hc1976
theorem hok1910 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨42, (some 85), 1, none⟩, ⟨46, none, 1, none⟩] hc1910 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨42, (some 85), 1, none⟩, ⟨46, none, 1, none⟩] 4 82 hc1911 hc1976 (by decide) hok1911 hok1976

def hc1909 : HCert := HCert.splitP 4 85 hc1910 hc1977
theorem hok1909 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨42, none, 1, none⟩, ⟨46, none, 1, none⟩] hc1909 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 8, none⟩, ⟨42, none, 1, none⟩, ⟨46, none, 1, none⟩] 4 85 hc1910 hc1977 (by decide) hok1910 hok1977

def hc1907 : HCert := HCert.splitE 3 7 hc1908 hc1909
theorem hok1907 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 7, none⟩, ⟨42, none, 1, none⟩, ⟨46, none, 1, none⟩] hc1907 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 7, none⟩, ⟨42, none, 1, none⟩, ⟨46, none, 1, none⟩] 3 7 hc1908 hc1909 (by decide) hok1908 hok1909

def hc1905 : HCert := HCert.splitE 3 6 hc1906 hc1907
theorem hok1905 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 6, none⟩, ⟨42, none, 1, none⟩, ⟨46, none, 1, none⟩] hc1905 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 8, none⟩, ⟨40, (some 40), 6, none⟩, ⟨42, none, 1, none⟩, ⟨46, none, 1, none⟩] 3 6 hc1906 hc1907 (by decide) hok1906 hok1907

def hc1903 : HCert := HCert.splitE 2 7 hc1904 hc1905
theorem hok1903 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 7, none⟩, ⟨40, (some 40), 6, none⟩, ⟨42, none, 1, none⟩, ⟨46, none, 1, none⟩] hc1903 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 7, none⟩, ⟨40, (some 40), 6, none⟩, ⟨42, none, 1, none⟩, ⟨46, none, 1, none⟩] 2 7 hc1904 hc1905 (by decide) hok1904 hok1905

def hc1829 : HCert := HCert.splitE 2 6 hc1830 hc1903
theorem hok1829 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, none⟩, ⟨40, (some 40), 6, none⟩, ⟨42, none, 1, none⟩, ⟨46, none, 1, none⟩] hc1829 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, none⟩, ⟨40, (some 40), 6, none⟩, ⟨42, none, 1, none⟩, ⟨46, none, 1, none⟩] 2 6 hc1830 hc1903 (by decide) hok1830 hok1903

def hc1827 : HCert := HCert.splitE 0 7 hc1828 hc1829
theorem hok1827 : checkH holes [⟨2, (some 2), 7, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, none⟩, ⟨40, (some 40), 6, none⟩, ⟨42, none, 1, none⟩, ⟨46, none, 1, none⟩] hc1827 = true :=
  @splitE_okH holes [⟨2, (some 2), 7, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, none⟩, ⟨40, (some 40), 6, none⟩, ⟨42, none, 1, none⟩, ⟨46, none, 1, none⟩] 0 7 hc1828 hc1829 (by decide) hok1828 hok1829

def hc1825 : HCert := HCert.splitE 0 6 hc1826 hc1827
theorem hok1825 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, none⟩, ⟨40, (some 40), 6, none⟩, ⟨42, none, 1, none⟩, ⟨46, none, 1, none⟩] hc1825 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, none⟩, ⟨40, (some 40), 6, none⟩, ⟨42, none, 1, none⟩, ⟨46, none, 1, none⟩] 0 6 hc1826 hc1827 (by decide) hok1826 hok1827

def hc1823 : HCert := HCert.splitE 3 5 hc1824 hc1825
theorem hok1823 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, none⟩, ⟨40, (some 40), 5, none⟩, ⟨42, none, 1, none⟩, ⟨46, none, 1, none⟩] hc1823 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, none⟩, ⟨40, (some 40), 5, none⟩, ⟨42, none, 1, none⟩, ⟨46, none, 1, none⟩] 3 5 hc1824 hc1825 (by decide) hok1824 hok1825

def hc1821 : HCert := HCert.splitE 3 4 hc1822 hc1823
theorem hok1821 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, none⟩, ⟨40, (some 40), 4, none⟩, ⟨42, none, 1, none⟩, ⟨46, none, 1, none⟩] hc1821 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 6, none⟩, ⟨40, (some 40), 4, none⟩, ⟨42, none, 1, none⟩, ⟨46, none, 1, none⟩] 3 4 hc1822 hc1823 (by decide) hok1822 hok1823

def hc1819 : HCert := HCert.splitE 2 5 hc1820 hc1821
theorem hok1819 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 5, none⟩, ⟨40, (some 40), 4, none⟩, ⟨42, none, 1, none⟩, ⟨46, none, 1, none⟩] hc1819 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 5, none⟩, ⟨40, (some 40), 4, none⟩, ⟨42, none, 1, none⟩, ⟨46, none, 1, none⟩] 2 5 hc1820 hc1821 (by decide) hok1820 hok1821

def hc1817 : HCert := HCert.splitE 2 4 hc1818 hc1819
theorem hok1817 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 4, none⟩, ⟨40, (some 40), 4, none⟩, ⟨42, none, 1, none⟩, ⟨46, none, 1, none⟩] hc1817 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 4, none⟩, ⟨40, (some 40), 4, none⟩, ⟨42, none, 1, none⟩, ⟨46, none, 1, none⟩] 2 4 hc1818 hc1819 (by decide) hok1818 hok1819

def hc1815 : HCert := HCert.splitE 0 5 hc1816 hc1817
theorem hok1815 : checkH holes [⟨2, (some 2), 5, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 4, none⟩, ⟨40, (some 40), 4, none⟩, ⟨42, none, 1, none⟩, ⟨46, none, 1, none⟩] hc1815 = true :=
  @splitE_okH holes [⟨2, (some 2), 5, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 4, none⟩, ⟨40, (some 40), 4, none⟩, ⟨42, none, 1, none⟩, ⟨46, none, 1, none⟩] 0 5 hc1816 hc1817 (by decide) hok1816 hok1817

def hc1813 : HCert := HCert.splitE 0 4 hc1814 hc1815
theorem hok1813 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 4, none⟩, ⟨40, (some 40), 4, none⟩, ⟨42, none, 1, none⟩, ⟨46, none, 1, none⟩] hc1813 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 4, none⟩, ⟨40, (some 40), 4, none⟩, ⟨42, none, 1, none⟩, ⟨46, none, 1, none⟩] 0 4 hc1814 hc1815 (by decide) hok1814 hok1815

def hc1811 : HCert := HCert.splitE 3 3 hc1812 hc1813
theorem hok1811 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 4, none⟩, ⟨40, (some 40), 3, none⟩, ⟨42, none, 1, none⟩, ⟨46, none, 1, none⟩] hc1811 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 4, none⟩, ⟨40, (some 40), 3, none⟩, ⟨42, none, 1, none⟩, ⟨46, none, 1, none⟩] 3 3 hc1812 hc1813 (by decide) hok1812 hok1813

def hc1809 : HCert := HCert.splitE 3 2 hc1810 hc1811
theorem hok1809 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 4, none⟩, ⟨40, (some 40), 2, none⟩, ⟨42, none, 1, none⟩, ⟨46, none, 1, none⟩] hc1809 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 4, none⟩, ⟨40, (some 40), 2, none⟩, ⟨42, none, 1, none⟩, ⟨46, none, 1, none⟩] 3 2 hc1810 hc1811 (by decide) hok1810 hok1811

def hc1807 : HCert := HCert.splitE 2 3 hc1808 hc1809
theorem hok1807 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 3, none⟩, ⟨40, (some 40), 2, none⟩, ⟨42, none, 1, none⟩, ⟨46, none, 1, none⟩] hc1807 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 3, none⟩, ⟨40, (some 40), 2, none⟩, ⟨42, none, 1, none⟩, ⟨46, none, 1, none⟩] 2 3 hc1808 hc1809 (by decide) hok1808 hok1809

def hc1805 : HCert := HCert.splitE 2 2 hc1806 hc1807
theorem hok1805 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 2, none⟩, ⟨40, (some 40), 2, none⟩, ⟨42, none, 1, none⟩, ⟨46, none, 1, none⟩] hc1805 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨30, (some 30), 2, none⟩, ⟨40, (some 40), 2, none⟩, ⟨42, none, 1, none⟩, ⟨46, none, 1, none⟩] 2 2 hc1806 hc1807 (by decide) hok1806 hok1807

def hc1804 : HCert := HCert.splitE 1 2 hc1805 hc1978
theorem hok1804 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 2, none⟩, ⟨30, (some 30), 2, none⟩, ⟨40, (some 40), 2, none⟩, ⟨42, none, 1, none⟩, ⟨46, none, 1, none⟩] hc1804 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 2, none⟩, ⟨30, (some 30), 2, none⟩, ⟨40, (some 40), 2, none⟩, ⟨42, none, 1, none⟩, ⟨46, none, 1, none⟩] 1 2 hc1805 hc1978 (by decide) hok1805 hok1978

def hc1802 : HCert := HCert.splitE 0 3 hc1803 hc1804
theorem hok1802 : checkH holes [⟨2, (some 2), 3, none⟩, ⟨4, (some 4), 2, none⟩, ⟨30, (some 30), 2, none⟩, ⟨40, (some 40), 2, none⟩, ⟨42, none, 1, none⟩, ⟨46, none, 1, none⟩] hc1802 = true :=
  @splitE_okH holes [⟨2, (some 2), 3, none⟩, ⟨4, (some 4), 2, none⟩, ⟨30, (some 30), 2, none⟩, ⟨40, (some 40), 2, none⟩, ⟨42, none, 1, none⟩, ⟨46, none, 1, none⟩] 0 3 hc1803 hc1804 (by decide) hok1803 hok1804

def hc1800 : HCert := HCert.splitE 0 2 hc1801 hc1802
theorem hok1800 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨30, (some 30), 2, none⟩, ⟨40, (some 40), 2, none⟩, ⟨42, none, 1, none⟩, ⟨46, none, 1, none⟩] hc1800 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨30, (some 30), 2, none⟩, ⟨40, (some 40), 2, none⟩, ⟨42, none, 1, none⟩, ⟨46, none, 1, none⟩] 0 2 hc1801 hc1802 (by decide) hok1801 hok1802

def hc1798 : HCert := HCert.splitE 3 1 hc1799 hc1800
theorem hok1798 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨30, (some 30), 2, none⟩, ⟨40, (some 40), 1, none⟩, ⟨42, none, 1, none⟩, ⟨46, none, 1, none⟩] hc1798 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨30, (some 30), 2, none⟩, ⟨40, (some 40), 1, none⟩, ⟨42, none, 1, none⟩, ⟨46, none, 1, none⟩] 3 1 hc1799 hc1800 (by decide) hok1799 hok1800

def hc1796 : HCert := HCert.splitE 1 1 hc1797 hc1798
theorem hok1796 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 2, none⟩, ⟨40, (some 40), 1, none⟩, ⟨42, none, 1, none⟩, ⟨46, none, 1, none⟩] hc1796 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 2, none⟩, ⟨40, (some 40), 1, none⟩, ⟨42, none, 1, none⟩, ⟨46, none, 1, none⟩] 1 1 hc1797 hc1798 (by decide) hok1797 hok1798

def hc1794 : HCert := HCert.splitE 2 1 hc1795 hc1796
theorem hok1794 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨40, (some 40), 1, none⟩, ⟨42, none, 1, none⟩, ⟨46, none, 1, none⟩] hc1794 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨40, (some 40), 1, none⟩, ⟨42, none, 1, none⟩, ⟨46, none, 1, none⟩] 2 1 hc1795 hc1796 (by decide) hok1795 hok1796

def hc1792 : HCert := HCert.splitE 0 1 hc1793 hc1794
theorem hok1792 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨40, (some 40), 1, none⟩, ⟨42, none, 1, none⟩, ⟨46, none, 1, none⟩] hc1792 = true :=
  @splitE_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨40, (some 40), 1, none⟩, ⟨42, none, 1, none⟩, ⟨46, none, 1, none⟩] 0 1 hc1793 hc1794 (by decide) hok1793 hok1794

def hc1790 : HCert := HCert.splitP 5 45 hc1791 hc1792
theorem hok1790 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨40, (some 40), 1, none⟩, ⟨42, none, 1, none⟩, ⟨43, none, 1, none⟩] hc1790 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨40, (some 40), 1, none⟩, ⟨42, none, 1, none⟩, ⟨43, none, 1, none⟩] 5 45 hc1791 hc1792 (by decide) hok1791 hok1792

def hc1789 : HCert := HCert.tight 4 hc1790
theorem hok1789 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨40, (some 40), 1, none⟩, ⟨42, none, 1, none⟩, ⟨42, none, 1, none⟩] hc1789 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨40, (some 40), 1, none⟩, ⟨42, none, 1, none⟩, ⟨42, none, 1, none⟩] 4 hc1790 (by decide) hok1790

def hc1787 : HCert := HCert.splitP 4 41 hc1788 hc1789
theorem hok1787 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨40, (some 40), 1, none⟩, ⟨41, none, 1, none⟩, ⟨42, none, 1, none⟩] hc1787 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨40, (some 40), 1, none⟩, ⟨41, none, 1, none⟩, ⟨42, none, 1, none⟩] 4 41 hc1788 hc1789 (by decide) hok1788 hok1789

def hc1786 : HCert := HCert.tight 4 hc1787
theorem hok1786 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨40, (some 40), 1, none⟩, ⟨41, none, 1, none⟩, ⟨33, none, 1, none⟩] hc1786 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨40, (some 40), 1, none⟩, ⟨41, none, 1, none⟩, ⟨33, none, 1, none⟩] 4 hc1787 (by decide) hok1787

def hc1785 : HCert := HCert.tight 3 hc1786
theorem hok1785 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨40, (some 40), 1, none⟩, ⟨32, none, 1, none⟩, ⟨33, none, 1, none⟩] hc1785 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨40, (some 40), 1, none⟩, ⟨32, none, 1, none⟩, ⟨33, none, 1, none⟩] 3 hc1786 (by decide) hok1786

def hc1983 : HCert := HCert.tight 4 hc1984
theorem hok1983 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨42, (some 42), 1, none⟩, ⟨43, none, 1, none⟩, ⟨33, none, 1, none⟩] hc1983 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨42, (some 42), 1, none⟩, ⟨43, none, 1, none⟩, ⟨33, none, 1, none⟩] 4 hc1984 (by decide) hok1984

def hc1982 : HCert := HCert.tight 3 hc1983
theorem hok1982 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨42, (some 42), 1, none⟩, ⟨32, none, 1, none⟩, ⟨33, none, 1, none⟩] hc1982 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨42, (some 42), 1, none⟩, ⟨32, none, 1, none⟩, ⟨33, none, 1, none⟩] 3 hc1983 (by decide) hok1983

def hc1993 : HCert := HCert.tight 4 hc1994
theorem hok1993 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨53, none, 1, none⟩, ⟨33, none, 1, none⟩] hc1993 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨53, none, 1, none⟩, ⟨33, none, 1, none⟩] 4 hc1994 (by decide) hok1994

def hc1992 : HCert := HCert.tight 3 hc1993
theorem hok1992 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨32, none, 1, none⟩, ⟨33, none, 1, none⟩] hc1992 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨32, none, 1, none⟩, ⟨33, none, 1, none⟩] 3 hc1993 (by decide) hok1993

def hc2025 : HCert := HCert.splitE 2 2 hc2026 hc2027
theorem hok2025 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨30, (some 30), 2, none⟩, ⟨60, (some 60), 2, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] hc2025 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨30, (some 30), 2, none⟩, ⟨60, (some 60), 2, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] 2 2 hc2026 hc2027 (by decide) hok2026 hok2027

def hc2023 : HCert := HCert.splitE 1 3 hc2024 hc2025
theorem hok2023 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 3, none⟩, ⟨30, (some 30), 2, none⟩, ⟨60, (some 60), 2, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] hc2023 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 3, none⟩, ⟨30, (some 30), 2, none⟩, ⟨60, (some 60), 2, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] 1 3 hc2024 hc2025 (by decide) hok2024 hok2025

def hc2021 : HCert := HCert.splitE 1 2 hc2022 hc2023
theorem hok2021 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 2, none⟩, ⟨30, (some 30), 2, none⟩, ⟨60, (some 60), 2, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] hc2021 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 2, none⟩, ⟨30, (some 30), 2, none⟩, ⟨60, (some 60), 2, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] 1 2 hc2022 hc2023 (by decide) hok2022 hok2023

def hc2019 : HCert := HCert.splitE 0 3 hc2020 hc2021
theorem hok2019 : checkH holes [⟨2, (some 2), 3, none⟩, ⟨4, (some 4), 2, none⟩, ⟨30, (some 30), 2, none⟩, ⟨60, (some 60), 2, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] hc2019 = true :=
  @splitE_okH holes [⟨2, (some 2), 3, none⟩, ⟨4, (some 4), 2, none⟩, ⟨30, (some 30), 2, none⟩, ⟨60, (some 60), 2, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] 0 3 hc2020 hc2021 (by decide) hok2020 hok2021

def hc2017 : HCert := HCert.splitE 0 2 hc2018 hc2019
theorem hok2017 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨30, (some 30), 2, none⟩, ⟨60, (some 60), 2, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] hc2017 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨30, (some 30), 2, none⟩, ⟨60, (some 60), 2, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] 0 2 hc2018 hc2019 (by decide) hok2018 hok2019

def hc2015 : HCert := HCert.splitE 3 1 hc2016 hc2017
theorem hok2015 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨30, (some 30), 2, none⟩, ⟨60, (some 60), 1, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] hc2015 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨30, (some 30), 2, none⟩, ⟨60, (some 60), 1, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] 3 1 hc2016 hc2017 (by decide) hok2016 hok2017

def hc2013 : HCert := HCert.splitE 1 1 hc2014 hc2015
theorem hok2013 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 2, none⟩, ⟨60, (some 60), 1, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] hc2013 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 2, none⟩, ⟨60, (some 60), 1, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] 1 1 hc2014 hc2015 (by decide) hok2014 hok2015

def hc2011 : HCert := HCert.splitE 2 1 hc2012 hc2013
theorem hok2011 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] hc2011 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] 2 1 hc2012 hc2013 (by decide) hok2012 hok2013

def hc2009 : HCert := HCert.splitE 0 1 hc2010 hc2011
theorem hok2009 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] hc2009 = true :=
  @splitE_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨66, none, 1, none⟩, ⟨70, none, 1, none⟩] 0 1 hc2010 hc2011 (by decide) hok2010 hok2011

def hc2007 : HCert := HCert.splitP 5 69 hc2008 hc2009
theorem hok2007 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨66, none, 1, none⟩, ⟨67, none, 1, none⟩] hc2007 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨66, none, 1, none⟩, ⟨67, none, 1, none⟩] 5 69 hc2008 hc2009 (by decide) hok2008 hok2009

def hc2006 : HCert := HCert.tight 4 hc2007
theorem hok2006 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨66, none, 1, none⟩, ⟨62, none, 1, none⟩] hc2006 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨66, none, 1, none⟩, ⟨62, none, 1, none⟩] 4 hc2007 (by decide) hok2007

def hc2004 : HCert := HCert.splitP 4 65 hc2005 hc2006
theorem hok2004 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨61, none, 1, none⟩, ⟨62, none, 1, none⟩] hc2004 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨61, none, 1, none⟩, ⟨62, none, 1, none⟩] 4 65 hc2005 hc2006 (by decide) hok2005 hok2006

def hc2003 : HCert := HCert.tight 4 hc2004
theorem hok2003 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨61, none, 1, none⟩, ⟨33, none, 1, none⟩] hc2003 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨61, none, 1, none⟩, ⟨33, none, 1, none⟩] 4 hc2004 (by decide) hok2004

def hc2002 : HCert := HCert.tight 3 hc2003
theorem hok2002 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨32, none, 1, none⟩, ⟨33, none, 1, none⟩] hc2002 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨32, none, 1, none⟩, ⟨33, none, 1, none⟩] 3 hc2003 (by decide) hok2003

def hc2001 : HCert := HCert.splitP 3 60 hc2002 hc2028
theorem hok2001 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨60, none, 1, none⟩, ⟨32, none, 1, none⟩, ⟨33, none, 1, none⟩] hc2001 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨60, none, 1, none⟩, ⟨32, none, 1, none⟩, ⟨33, none, 1, none⟩] 3 60 hc2002 hc2028 (by decide) hok2002 hok2028

def hc1999 : HCert := HCert.splitP 3 59 hc2000 hc2001
theorem hok1999 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨59, none, 1, none⟩, ⟨32, none, 1, none⟩, ⟨33, none, 1, none⟩] hc1999 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨59, none, 1, none⟩, ⟨32, none, 1, none⟩, ⟨33, none, 1, none⟩] 3 59 hc2000 hc2001 (by decide) hok2000 hok2001

def hc1997 : HCert := HCert.splitP 3 58 hc1998 hc1999
theorem hok1997 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨58, none, 1, none⟩, ⟨32, none, 1, none⟩, ⟨33, none, 1, none⟩] hc1997 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨58, none, 1, none⟩, ⟨32, none, 1, none⟩, ⟨33, none, 1, none⟩] 3 58 hc1998 hc1999 (by decide) hok1998 hok1999

def hc1995 : HCert := HCert.splitP 3 57 hc1996 hc1997
theorem hok1995 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨53, none, 1, none⟩, ⟨32, none, 1, none⟩, ⟨33, none, 1, none⟩] hc1995 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨53, none, 1, none⟩, ⟨32, none, 1, none⟩, ⟨33, none, 1, none⟩] 3 57 hc1996 hc1997 (by decide) hok1996 hok1997

def hc1991 : HCert := HCert.splitP 3 52 hc1992 hc1995
theorem hok1991 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨52, none, 1, none⟩, ⟨32, none, 1, none⟩, ⟨33, none, 1, none⟩] hc1991 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨52, none, 1, none⟩, ⟨32, none, 1, none⟩, ⟨33, none, 1, none⟩] 3 52 hc1992 hc1995 (by decide) hok1992 hok1995

def hc1989 : HCert := HCert.splitP 3 51 hc1990 hc1991
theorem hok1989 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨47, none, 1, none⟩, ⟨32, none, 1, none⟩, ⟨33, none, 1, none⟩] hc1989 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨47, none, 1, none⟩, ⟨32, none, 1, none⟩, ⟨33, none, 1, none⟩] 3 51 hc1990 hc1991 (by decide) hok1990 hok1991

def hc1987 : HCert := HCert.splitP 3 46 hc1988 hc1989
theorem hok1987 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨46, none, 1, none⟩, ⟨32, none, 1, none⟩, ⟨33, none, 1, none⟩] hc1987 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨46, none, 1, none⟩, ⟨32, none, 1, none⟩, ⟨33, none, 1, none⟩] 3 46 hc1988 hc1989 (by decide) hok1988 hok1989

def hc1985 : HCert := HCert.splitP 3 45 hc1986 hc1987
theorem hok1985 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨43, none, 1, none⟩, ⟨32, none, 1, none⟩, ⟨33, none, 1, none⟩] hc1985 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨43, none, 1, none⟩, ⟨32, none, 1, none⟩, ⟨33, none, 1, none⟩] 3 45 hc1986 hc1987 (by decide) hok1986 hok1987

def hc1981 : HCert := HCert.splitP 3 42 hc1982 hc1985
theorem hok1981 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨42, none, 1, none⟩, ⟨32, none, 1, none⟩, ⟨33, none, 1, none⟩] hc1981 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨42, none, 1, none⟩, ⟨32, none, 1, none⟩, ⟨33, none, 1, none⟩] 3 42 hc1982 hc1985 (by decide) hok1982 hok1985

def hc1979 : HCert := HCert.splitP 3 41 hc1980 hc1981
theorem hok1979 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨41, none, 1, none⟩, ⟨32, none, 1, none⟩, ⟨33, none, 1, none⟩] hc1979 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨41, none, 1, none⟩, ⟨32, none, 1, none⟩, ⟨33, none, 1, none⟩] 3 41 hc1980 hc1981 (by decide) hok1980 hok1981

def hc1784 : HCert := HCert.splitP 3 40 hc1785 hc1979
theorem hok1784 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨40, none, 1, none⟩, ⟨32, none, 1, none⟩, ⟨33, none, 1, none⟩] hc1784 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨40, none, 1, none⟩, ⟨32, none, 1, none⟩, ⟨33, none, 1, none⟩] 3 40 hc1785 hc1979 (by decide) hok1785 hok1979

def hc1782 : HCert := HCert.splitP 3 39 hc1783 hc1784
theorem hok1782 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨37, none, 1, none⟩, ⟨32, none, 1, none⟩, ⟨33, none, 1, none⟩] hc1782 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨37, none, 1, none⟩, ⟨32, none, 1, none⟩, ⟨33, none, 1, none⟩] 3 39 hc1783 hc1784 (by decide) hok1783 hok1784

def hc1778 : HCert := HCert.splitP 3 36 hc1779 hc1782
theorem hok1778 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, none, 1, none⟩, ⟨32, none, 1, none⟩, ⟨33, none, 1, none⟩] hc1778 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, none, 1, none⟩, ⟨32, none, 1, none⟩, ⟨33, none, 1, none⟩] 3 36 hc1779 hc1782 (by decide) hok1779 hok1782

def hc1776 : HCert := HCert.splitP 3 35 hc1777 hc1778
theorem hok1776 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨31, none, 1, none⟩, ⟨32, none, 1, none⟩, ⟨33, none, 1, none⟩] hc1776 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨31, none, 1, none⟩, ⟨32, none, 1, none⟩, ⟨33, none, 1, none⟩] 3 35 hc1777 hc1778 (by decide) hok1777 hok1778

def hc1775 : HCert := HCert.tight 4 hc1776
theorem hok1775 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨31, none, 1, none⟩, ⟨32, none, 1, none⟩, ⟨8, none, 1, none⟩] hc1775 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨31, none, 1, none⟩, ⟨32, none, 1, none⟩, ⟨8, none, 1, none⟩] 4 hc1776 (by decide) hok1776

def hc1774 : HCert := HCert.tight 3 hc1775
theorem hok1774 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨31, none, 1, none⟩, ⟨7, none, 1, none⟩, ⟨8, none, 1, none⟩] hc1774 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨31, none, 1, none⟩, ⟨7, none, 1, none⟩, ⟨8, none, 1, none⟩] 3 hc1775 (by decide) hok1775

def hc1773 : HCert := HCert.tight 2 hc1774
theorem hok1773 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨6, none, 1, none⟩, ⟨7, none, 1, none⟩, ⟨8, none, 1, none⟩] hc1773 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨6, none, 1, none⟩, ⟨7, none, 1, none⟩, ⟨8, none, 1, none⟩] 2 hc1774 (by decide) hok1774

def hc2034 : HCert := HCert.tight 4 hc2035
theorem hok2034 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨37, none, 1, none⟩, ⟨38, none, 1, none⟩, ⟨8, none, 1, none⟩] hc2034 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨37, none, 1, none⟩, ⟨38, none, 1, none⟩, ⟨8, none, 1, none⟩] 4 hc2035 (by decide) hok2035

def hc2033 : HCert := HCert.tight 3 hc2034
theorem hok2033 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨37, none, 1, none⟩, ⟨7, none, 1, none⟩, ⟨8, none, 1, none⟩] hc2033 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨37, none, 1, none⟩, ⟨7, none, 1, none⟩, ⟨8, none, 1, none⟩] 3 hc2034 (by decide) hok2034

def hc2032 : HCert := HCert.tight 2 hc2033
theorem hok2032 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨6, none, 1, none⟩, ⟨7, none, 1, none⟩, ⟨8, none, 1, none⟩] hc2032 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨6, none, 1, none⟩, ⟨7, none, 1, none⟩, ⟨8, none, 1, none⟩] 2 hc2033 (by decide) hok2033

def hc2031 : HCert := HCert.splitP 2 36 hc2032 hc2036
theorem hok2031 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨36, none, 1, none⟩, ⟨6, none, 1, none⟩, ⟨7, none, 1, none⟩, ⟨8, none, 1, none⟩] hc2031 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨36, none, 1, none⟩, ⟨6, none, 1, none⟩, ⟨7, none, 1, none⟩, ⟨8, none, 1, none⟩] 2 36 hc2032 hc2036 (by decide) hok2032 hok2036

def hc2029 : HCert := HCert.splitP 2 35 hc2030 hc2031
theorem hok2029 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨31, none, 1, none⟩, ⟨6, none, 1, none⟩, ⟨7, none, 1, none⟩, ⟨8, none, 1, none⟩] hc2029 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨31, none, 1, none⟩, ⟨6, none, 1, none⟩, ⟨7, none, 1, none⟩, ⟨8, none, 1, none⟩] 2 35 hc2030 hc2031 (by decide) hok2030 hok2031

def hc1772 : HCert := HCert.splitP 2 30 hc1773 hc2029
theorem hok1772 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, none, 1, none⟩, ⟨6, none, 1, none⟩, ⟨7, none, 1, none⟩, ⟨8, none, 1, none⟩] hc1772 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, none, 1, none⟩, ⟨6, none, 1, none⟩, ⟨7, none, 1, none⟩, ⟨8, none, 1, none⟩] 2 30 hc1773 hc2029 (by decide) hok1773 hok2029

def hc1770 : HCert := HCert.splitP 2 29 hc1771 hc1772
theorem hok1770 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨29, none, 1, none⟩, ⟨6, none, 1, none⟩, ⟨7, none, 1, none⟩, ⟨8, none, 1, none⟩] hc1770 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨29, none, 1, none⟩, ⟨6, none, 1, none⟩, ⟨7, none, 1, none⟩, ⟨8, none, 1, none⟩] 2 29 hc1771 hc1772 (by decide) hok1771 hok1772

def hc1569 : HCert := HCert.splitP 2 28 hc1570 hc1770
theorem hok1569 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, none, 1, none⟩, ⟨6, none, 1, none⟩, ⟨7, none, 1, none⟩, ⟨8, none, 1, none⟩] hc1569 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨28, none, 1, none⟩, ⟨6, none, 1, none⟩, ⟨7, none, 1, none⟩, ⟨8, none, 1, none⟩] 2 28 hc1570 hc1770 (by decide) hok1570 hok1770

def hc1567 : HCert := HCert.splitP 2 27 hc1568 hc1569
theorem hok1567 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨23, none, 1, none⟩, ⟨6, none, 1, none⟩, ⟨7, none, 1, none⟩, ⟨8, none, 1, none⟩] hc1567 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨23, none, 1, none⟩, ⟨6, none, 1, none⟩, ⟨7, none, 1, none⟩, ⟨8, none, 1, none⟩] 2 27 hc1568 hc1569 (by decide) hok1568 hok1569

def hc1309 : HCert := HCert.splitP 2 22 hc1310 hc1567
theorem hok1309 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, none, 1, none⟩, ⟨6, none, 1, none⟩, ⟨7, none, 1, none⟩, ⟨8, none, 1, none⟩] hc1309 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, none, 1, none⟩, ⟨6, none, 1, none⟩, ⟨7, none, 1, none⟩, ⟨8, none, 1, none⟩] 2 22 hc1310 hc1567 (by decide) hok1310 hok1567

def hc1307 : HCert := HCert.splitP 2 21 hc1308 hc1309
theorem hok1307 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨19, none, 1, none⟩, ⟨6, none, 1, none⟩, ⟨7, none, 1, none⟩, ⟨8, none, 1, none⟩] hc1307 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨19, none, 1, none⟩, ⟨6, none, 1, none⟩, ⟨7, none, 1, none⟩, ⟨8, none, 1, none⟩] 2 21 hc1308 hc1309 (by decide) hok1308 hok1309

def hc758 : HCert := HCert.splitP 2 18 hc759 hc1307
theorem hok758 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, none, 1, none⟩, ⟨6, none, 1, none⟩, ⟨7, none, 1, none⟩, ⟨8, none, 1, none⟩] hc758 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨18, none, 1, none⟩, ⟨6, none, 1, none⟩, ⟨7, none, 1, none⟩, ⟨8, none, 1, none⟩] 2 18 hc759 hc1307 (by decide) hok759 hok1307

def hc756 : HCert := HCert.splitP 2 17 hc757 hc758
theorem hok756 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨17, none, 1, none⟩, ⟨6, none, 1, none⟩, ⟨7, none, 1, none⟩, ⟨8, none, 1, none⟩] hc756 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨17, none, 1, none⟩, ⟨6, none, 1, none⟩, ⟨7, none, 1, none⟩, ⟨8, none, 1, none⟩] 2 17 hc757 hc758 (by decide) hok757 hok758

def hc546 : HCert := HCert.splitP 2 16 hc547 hc756
theorem hok546 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, none, 1, none⟩, ⟨6, none, 1, none⟩, ⟨7, none, 1, none⟩, ⟨8, none, 1, none⟩] hc546 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, none, 1, none⟩, ⟨6, none, 1, none⟩, ⟨7, none, 1, none⟩, ⟨8, none, 1, none⟩] 2 16 hc547 hc756 (by decide) hok547 hok756

def hc544 : HCert := HCert.splitP 2 15 hc545 hc546
theorem hok544 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨13, none, 1, none⟩, ⟨6, none, 1, none⟩, ⟨7, none, 1, none⟩, ⟨8, none, 1, none⟩] hc544 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨13, none, 1, none⟩, ⟨6, none, 1, none⟩, ⟨7, none, 1, none⟩, ⟨8, none, 1, none⟩] 2 15 hc545 hc546 (by decide) hok545 hok546

def hc428 : HCert := HCert.splitP 2 12 hc429 hc544
theorem hok428 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, none, 1, none⟩, ⟨6, none, 1, none⟩, ⟨7, none, 1, none⟩, ⟨8, none, 1, none⟩] hc428 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, none, 1, none⟩, ⟨6, none, 1, none⟩, ⟨7, none, 1, none⟩, ⟨8, none, 1, none⟩] 2 12 hc429 hc544 (by decide) hok429 hok544

def hc426 : HCert := HCert.splitP 2 11 hc427 hc428
theorem hok426 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨11, none, 1, none⟩, ⟨6, none, 1, none⟩, ⟨7, none, 1, none⟩, ⟨8, none, 1, none⟩] hc426 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨11, none, 1, none⟩, ⟨6, none, 1, none⟩, ⟨7, none, 1, none⟩, ⟨8, none, 1, none⟩] 2 11 hc427 hc428 (by decide) hok427 hok428

def hc6 : HCert := HCert.splitP 2 10 hc7 hc426
theorem hok6 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, none, 1, none⟩, ⟨6, none, 1, none⟩, ⟨7, none, 1, none⟩, ⟨8, none, 1, none⟩] hc6 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, none, 1, none⟩, ⟨6, none, 1, none⟩, ⟨7, none, 1, none⟩, ⟨8, none, 1, none⟩] 2 10 hc7 hc426 (by decide) hok7 hok426

def hc4 : HCert := HCert.splitP 2 9 hc5 hc6
theorem hok4 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨7, none, 1, none⟩, ⟨6, none, 1, none⟩, ⟨7, none, 1, none⟩, ⟨8, none, 1, none⟩] hc4 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨7, none, 1, none⟩, ⟨6, none, 1, none⟩, ⟨7, none, 1, none⟩, ⟨8, none, 1, none⟩] 2 9 hc5 hc6 (by decide) hok5 hok6

def hc2 : HCert := HCert.splitP 2 6 hc3 hc4
theorem hok2 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨6, none, 1, none⟩, ⟨6, none, 1, none⟩, ⟨7, none, 1, none⟩, ⟨8, none, 1, none⟩] hc2 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨6, none, 1, none⟩, ⟨6, none, 1, none⟩, ⟨7, none, 1, none⟩, ⟨8, none, 1, none⟩] 2 6 hc3 hc4 (by decide) hok3 hok4

def hc0 : HCert := HCert.splitP 2 5 hc1 hc2
theorem hok0 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨5, none, 1, none⟩, ⟨6, none, 1, none⟩, ⟨7, none, 1, none⟩, ⟨8, none, 1, none⟩] hc0 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨5, none, 1, none⟩, ⟨6, none, 1, none⟩, ⟨7, none, 1, none⟩, ⟨8, none, 1, none⟩] 2 5 hc1 hc2 (by decide) hok1 hok2

/-- The whole certificate with holes on the open box. -/
theorem cert_ok : checkH holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨5, none, 1, none⟩, ⟨6, none, 1, none⟩, ⟨7, none, 1, none⟩, ⟨8, none, 1, none⟩] hc0 = true := hok0

end LibAOmega6Q5HBox

#print axioms LibAOmega6Q5HBox.cert_ok
