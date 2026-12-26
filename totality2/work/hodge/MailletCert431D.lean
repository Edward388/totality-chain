/-
  hodge/MailletCert431D.lean — T41 (goal G849g): the Maillet matrix for p = 431, A[t][x] = 2⟨t x⟩ − p (1 ≤ t, x ≤ 215),
  by the formula rowA (tools/maillet_cert_blk.py); the 14 row blocks of B are in hodge/MailletCert431B<i>.
-/
import hodge.CertSplit2
import hodge.MailletBridge

namespace MailletCert431D
open MailletLin MailletBridge

def A : List (List Int) := (rng 1 215).map (fun t => rowA (430 + 1) t (rng 1 215))

end MailletCert431D
