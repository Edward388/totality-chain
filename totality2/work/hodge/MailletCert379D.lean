/-
  hodge/MailletCert379D.lean — T41 (goal G849g): the Maillet matrix for p = 379, A[t][x] = 2⟨t x⟩ − p (1 ≤ t, x ≤ 189),
  by the formula rowA (tools/maillet_cert_blk.py); the 12 row blocks of B are in hodge/MailletCert379B<i>.
-/
import hodge.CertSplit2
import hodge.MailletBridge

namespace MailletCert379D
open MailletLin MailletBridge

def A : List (List Int) := (rng 1 189).map (fun t => rowA (378 + 1) t (rng 1 189))

end MailletCert379D
