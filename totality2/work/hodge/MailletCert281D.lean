/-
  hodge/MailletCert281D.lean — T41 (goal G849g): the Maillet matrix for p = 281, A[t][x] = 2⟨t x⟩ − p (1 ≤ t, x ≤ 140),
  by the formula rowA (tools/maillet_cert_blk.py); the 9 row blocks of B are in hodge/MailletCert281B<i>.
-/
import hodge.CertSplit2
import hodge.MailletBridge

namespace MailletCert281D
open MailletLin MailletBridge

def A : List (List Int) := (rng 1 140).map (fun t => rowA (280 + 1) t (rng 1 140))

end MailletCert281D
