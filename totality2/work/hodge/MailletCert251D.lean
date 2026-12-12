/-
  hodge/MailletCert251D.lean — T41 (goal G849g): the Maillet matrix for p = 251, A[t][x] = 2⟨t x⟩ − p (1 ≤ t, x ≤ 125),
  by the formula rowA (tools/maillet_cert_blk.py); the 8 row blocks of B are in hodge/MailletCert251B<i>.
-/
import hodge.CertSplit2
import hodge.MailletBridge

namespace MailletCert251D
open MailletLin MailletBridge

def A : List (List Int) := (rng 1 125).map (fun t => rowA (250 + 1) t (rng 1 125))

end MailletCert251D
