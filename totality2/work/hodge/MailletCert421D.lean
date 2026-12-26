/-
  hodge/MailletCert421D.lean — T41 (goal G849g): the Maillet matrix for p = 421, A[t][x] = 2⟨t x⟩ − p (1 ≤ t, x ≤ 210),
  by the formula rowA (tools/maillet_cert_blk.py); the 14 row blocks of B are in hodge/MailletCert421B<i>.
-/
import hodge.CertSplit2
import hodge.MailletBridge

namespace MailletCert421D
open MailletLin MailletBridge

def A : List (List Int) := (rng 1 210).map (fun t => rowA (420 + 1) t (rng 1 210))

end MailletCert421D
