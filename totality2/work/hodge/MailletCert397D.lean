/-
  hodge/MailletCert397D.lean — T41 (goal G849g): the Maillet matrix for p = 397, A[t][x] = 2⟨t x⟩ − p (1 ≤ t, x ≤ 198),
  by the formula rowA (tools/maillet_cert_blk.py); the 13 row blocks of B are in hodge/MailletCert397B<i>.
-/
import hodge.CertSplit2
import hodge.MailletBridge

namespace MailletCert397D
open MailletLin MailletBridge

def A : List (List Int) := (rng 1 198).map (fun t => rowA (396 + 1) t (rng 1 198))

end MailletCert397D
