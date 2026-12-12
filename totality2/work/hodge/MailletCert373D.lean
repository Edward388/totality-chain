/-
  hodge/MailletCert373D.lean — T41 (goal G849g): the Maillet matrix for p = 373, A[t][x] = 2⟨t x⟩ − p (1 ≤ t, x ≤ 186),
  by the formula rowA (tools/maillet_cert_blk.py); the 12 row blocks of B are in hodge/MailletCert373B<i>.
-/
import hodge.CertSplit2
import hodge.MailletBridge

namespace MailletCert373D
open MailletLin MailletBridge

def A : List (List Int) := (rng 1 186).map (fun t => rowA (372 + 1) t (rng 1 186))

end MailletCert373D
