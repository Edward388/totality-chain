/-
  hodge/MailletCert347D.lean — T41 (goal G849g): the Maillet matrix for p = 347, A[t][x] = 2⟨t x⟩ − p (1 ≤ t, x ≤ 173),
  by the formula rowA (tools/maillet_cert_blk.py); the 11 row blocks of B are in hodge/MailletCert347B<i>.
-/
import hodge.CertSplit2
import hodge.MailletBridge

namespace MailletCert347D
open MailletLin MailletBridge

def A : List (List Int) := (rng 1 173).map (fun t => rowA (346 + 1) t (rng 1 173))

end MailletCert347D
