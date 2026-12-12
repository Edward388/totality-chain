/-
  hodge/MailletCert353D.lean — T41 (goal G849g): the Maillet matrix for p = 353, A[t][x] = 2⟨t x⟩ − p (1 ≤ t, x ≤ 176),
  by the formula rowA (tools/maillet_cert_blk.py); the 11 row blocks of B are in hodge/MailletCert353B<i>.
-/
import hodge.CertSplit2
import hodge.MailletBridge

namespace MailletCert353D
open MailletLin MailletBridge

def A : List (List Int) := (rng 1 176).map (fun t => rowA (352 + 1) t (rng 1 176))

end MailletCert353D
