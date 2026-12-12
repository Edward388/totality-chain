/-
  hodge/MailletCert233D.lean — T41 (goal G849g): the Maillet matrix for p = 233, A[t][x] = 2⟨t x⟩ − p (1 ≤ t, x ≤ 116),
  by the formula rowA (tools/maillet_cert_blk.py); the 8 row blocks of B are in hodge/MailletCert233B<i>.
-/
import hodge.CertSplit2
import hodge.MailletBridge

namespace MailletCert233D
open MailletLin MailletBridge

def A : List (List Int) := (rng 1 116).map (fun t => rowA (232 + 1) t (rng 1 116))

end MailletCert233D
