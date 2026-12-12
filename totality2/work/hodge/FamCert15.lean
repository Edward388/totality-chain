/-
  hodge/FamCert15.lean — T41 (goal G865d): rank certificate for the balance matrix of F′_15 (n = 14): the rows of
  A (balance equations on 13 unit columns, restricted to the first 13 elements of F′_15) combine under the
  integer matrix B to d·I, d = 420, and B applied to the last element's column values is W (tools/g865_cert.py).
  With hodge/MailletLin1.kernel_affine: every balanced 0/1 indicator is fixed by its last entry. Lean 4 core, rfl.
-/
import hodge.MailletLin1

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace FamCert15
open MailletLin

def A : List (List Int) := [[-208, -152, -124, -96, -68, -40, -12, 16, 44, 72, 100, 128, 156], [-188, 8, -104, 204, 92, -20, -132, 176, 64, -48, -160, 148, 36], [-184, 124, 68, 12, -44, -100, -156, 208, 152, 96, 40, -16, -72], [-176, -64, -8, 48, 104, 160, -204, -148, -92, -36, 20, 76, 132], [-172, 52, 164, -144, -32, 80, 192, -116, -4, 108, -200, -88, 24], [-164, -136, 88, -108, 116, -80, 144, -52, 172, -24, 200, 4, -192], [-152, -208, 184, 156, 128, 100, 72, 44, 16, -12, -40, -68, -96], [-148, -92, -64, -36, -8, 20, 48, 76, 104, 132, 160, 188, -204], [-136, -164, 32, -192, 4, 200, -24, 172, -52, 144, -80, 116, -108], [-128, 68, -44, -156, 152, 40, -72, -184, 124, 12, -100, 208, 96], [-124, 184, 128, 72, 16, -40, -96, -152, -208, 156, 100, 44, -12], [-92, -148, -176, -204, 188, 160, 132, 104, 76, 48, 20, -8, -36], [-88, -32, -4, 24, 52, 80, 108, 136, 164, 192, -200, -172, -144]]
def B : List (List Int) := [[0, -1, 0, -1, -1, -1, 1, 0, 0, 1, 0, 0, 0], [-1, 0, 1, 0, 1, -1, 0, 1, -1, 0, 0, 1, -1], [0, -1, 1, -1, 0, -1, 2, 0, 0, 1, 0, 0, -1], [0, 0, 0, 0, 0, -1, 1, 1, -1, 0, 0, 0, 0], [0, 0, 0, -1, -1, 0, 1, -1, 0, 1, 1, 1, 0], [-1, -1, 1, 1, 1, -2, 1, 2, -1, 0, -1, 1, -1], [0, 0, 0, -1, 1, -1, 1, 1, -1, 0, 0, 1, -1], [0, 0, 1, -1, 0, -1, 1, 0, 0, 0, 0, 1, -1], [0, -1, 1, 0, 0, -1, 1, 1, -1, 1, -1, 0, 0], [1, -1, 0, -1, -1, -1, 1, 0, 0, 1, 1, 0, 1], [0, -1, 1, 0, 0, -1, 1, 1, -1, 0, 0, 1, -1], [0, 0, 0, -1, 0, -1, 1, 1, 0, 1, 0, 0, -1], [1, -1, 1, -1, 0, -2, 2, 0, -1, 1, 0, 1, -1]]
def cl : List Int := [184, -76, -128, 188, 136, 32, -124, -176, 88, -16, -68, -64, -116]
def W : List Int := [-420, -420, -420, -420, -420, -420, -420, -420, -420, -420, -420, -420, -420]

theorem allLen_A : allLen 13 A = true := rfl
theorem cert : lcs 13 B A = sid 420 13 := rfl
theorem w_eq : mv B cl = W := rfl

end FamCert15

#print axioms FamCert15.allLen_A
#print axioms FamCert15.cert
#print axioms FamCert15.w_eq
