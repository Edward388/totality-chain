/-
  hodge/MailletCert439D.lean — T41 (goal G849g): the Maillet matrix for p = 439, A[t][x] = 2⟨t x⟩ − p (1 ≤ t, x ≤ 219),
  by the formula rowA (tools/maillet_cert_blk.py); the 14 row blocks of B are in hodge/MailletCert439B<i>.
-/
import hodge.CertSplit2
import hodge.MailletBridge

namespace MailletCert439D
open MailletLin MailletBridge

def A : List (List Int) := (rng 1 219).map (fun t => rowA (438 + 1) t (rng 1 219))

end MailletCert439D
