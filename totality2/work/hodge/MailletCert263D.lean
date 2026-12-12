/-
  hodge/MailletCert263D.lean — T41 (goal G849g): the Maillet matrix for p = 263, A[t][x] = 2⟨t x⟩ − p (1 ≤ t, x ≤ 131),
  by the formula rowA (tools/maillet_cert_blk.py); the 9 row blocks of B are in hodge/MailletCert263B<i>.
-/
import hodge.CertSplit2
import hodge.MailletBridge

namespace MailletCert263D
open MailletLin MailletBridge

def A : List (List Int) := (rng 1 131).map (fun t => rowA (262 + 1) t (rng 1 131))

end MailletCert263D
