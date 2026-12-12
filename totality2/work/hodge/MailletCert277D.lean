/-
  hodge/MailletCert277D.lean — T41 (goal G849g): the Maillet matrix for p = 277, A[t][x] = 2⟨t x⟩ − p (1 ≤ t, x ≤ 138),
  by the formula rowA (tools/maillet_cert_blk.py); the 9 row blocks of B are in hodge/MailletCert277B<i>.
-/
import hodge.CertSplit2
import hodge.MailletBridge

namespace MailletCert277D
open MailletLin MailletBridge

def A : List (List Int) := (rng 1 138).map (fun t => rowA (276 + 1) t (rng 1 138))

end MailletCert277D
