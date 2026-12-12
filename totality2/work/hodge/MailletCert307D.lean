/-
  hodge/MailletCert307D.lean — T41 (goal G849g): the Maillet matrix for p = 307, A[t][x] = 2⟨t x⟩ − p (1 ≤ t, x ≤ 153),
  by the formula rowA (tools/maillet_cert_blk.py); the 10 row blocks of B are in hodge/MailletCert307B<i>.
-/
import hodge.CertSplit2
import hodge.MailletBridge

namespace MailletCert307D
open MailletLin MailletBridge

def A : List (List Int) := (rng 1 153).map (fun t => rowA (306 + 1) t (rng 1 153))

end MailletCert307D
