/-
  hodge/MailletCert257D.lean — T41 (goal G849g): the Maillet matrix for p = 257, A[t][x] = 2⟨t x⟩ − p (1 ≤ t, x ≤ 128),
  by the formula rowA (tools/maillet_cert_blk.py); the 8 row blocks of B are in hodge/MailletCert257B<i>.
-/
import hodge.CertSplit2
import hodge.MailletBridge

namespace MailletCert257D
open MailletLin MailletBridge

def A : List (List Int) := (rng 1 128).map (fun t => rowA (256 + 1) t (rng 1 128))

end MailletCert257D
