/-
  hodge/MailletCert239D.lean — T41 (goal G849g): the Maillet matrix for p = 239, A[t][x] = 2⟨t x⟩ − p (1 ≤ t, x ≤ 119),
  by the formula rowA (tools/maillet_cert_blk.py); the 8 row blocks of B are in hodge/MailletCert239B<i>.
-/
import hodge.CertSplit2
import hodge.MailletBridge

namespace MailletCert239D
open MailletLin MailletBridge

def A : List (List Int) := (rng 1 119).map (fun t => rowA (238 + 1) t (rng 1 119))

end MailletCert239D
