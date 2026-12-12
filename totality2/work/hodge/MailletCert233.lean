/-
  hodge/MailletCert233.lean — T41 (goals G849b, G849c, G849g): for p = 233 the 116 × 116 matrix A[t][x] = 2⟨t x⟩ − p
  (1 ≤ t, x ≤ 116) is invertible over ℚ: an integer matrix B (assembled from 8 row blocks, hodge/CertSplit2) with
  B · A = d · I, d = 162254550124411690657717222388310172346218178167234 (tools/maillet_cert_blk.py). With the finite check deltaOK and hodge/MailletBridge: every
  balanced list with entries in (0, 233) is a union of complementary pairs, at every length. Lean 4 core, rfl.
-/
import hodge.MailletCert233B0
import hodge.MailletCert233B1
import hodge.MailletCert233B2
import hodge.MailletCert233B3
import hodge.MailletCert233B4
import hodge.MailletCert233B5
import hodge.MailletCert233B6
import hodge.MailletCert233B7

set_option maxHeartbeats 0

namespace MailletCert233
open MailletLin MailletBridge

def A : List (List Int) := MailletCert233D.A
def B : List (List Int) := MailletCert233B0.B0 ++ (MailletCert233B1.B1 ++ (MailletCert233B2.B2 ++ (MailletCert233B3.B3 ++ (MailletCert233B4.B4 ++ (MailletCert233B5.B5 ++ (MailletCert233B6.B6 ++ (MailletCert233B7.B7)))))))

theorem A_def : A = (rng 1 116).map (fun t => rowA (232 + 1) t (rng 1 116)) := rfl
set_option maxRecDepth 100000 in
theorem len : allLen 116 A = true := rfl
set_option maxRecDepth 100000 in
theorem cert : lcs 116 B A = sid 162254550124411690657717222388310172346218178167234 116 :=
  CertSplit2.cert_suffix 116 16 (sid 162254550124411690657717222388310172346218178167234 116) MailletCert233D.A MailletCert233B0.B0 (MailletCert233B1.B1 ++ (MailletCert233B2.B2 ++ (MailletCert233B3.B3 ++ (MailletCert233B4.B4 ++ (MailletCert233B5.B5 ++ (MailletCert233B6.B6 ++ (MailletCert233B7.B7))))))) MailletCert233B0.blk
    (CertSplit2.cert_suffix 116 16 (List.drop 16 (sid 162254550124411690657717222388310172346218178167234 116)) MailletCert233D.A MailletCert233B1.B1 (MailletCert233B2.B2 ++ (MailletCert233B3.B3 ++ (MailletCert233B4.B4 ++ (MailletCert233B5.B5 ++ (MailletCert233B6.B6 ++ (MailletCert233B7.B7)))))) MailletCert233B1.blk
    (CertSplit2.cert_suffix 116 16 (List.drop 16 (List.drop 16 (sid 162254550124411690657717222388310172346218178167234 116))) MailletCert233D.A MailletCert233B2.B2 (MailletCert233B3.B3 ++ (MailletCert233B4.B4 ++ (MailletCert233B5.B5 ++ (MailletCert233B6.B6 ++ (MailletCert233B7.B7))))) MailletCert233B2.blk
    (CertSplit2.cert_suffix 116 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 162254550124411690657717222388310172346218178167234 116)))) MailletCert233D.A MailletCert233B3.B3 (MailletCert233B4.B4 ++ (MailletCert233B5.B5 ++ (MailletCert233B6.B6 ++ (MailletCert233B7.B7)))) MailletCert233B3.blk
    (CertSplit2.cert_suffix 116 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 162254550124411690657717222388310172346218178167234 116))))) MailletCert233D.A MailletCert233B4.B4 (MailletCert233B5.B5 ++ (MailletCert233B6.B6 ++ (MailletCert233B7.B7))) MailletCert233B4.blk
    (CertSplit2.cert_suffix 116 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 162254550124411690657717222388310172346218178167234 116)))))) MailletCert233D.A MailletCert233B5.B5 (MailletCert233B6.B6 ++ (MailletCert233B7.B7)) MailletCert233B5.blk
    (CertSplit2.cert_suffix 116 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 162254550124411690657717222388310172346218178167234 116))))))) MailletCert233D.A MailletCert233B6.B6 (MailletCert233B7.B7) MailletCert233B6.blk
    (CertSplit2.cert_last 116 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 162254550124411690657717222388310172346218178167234 116)))))))) MailletCert233D.A MailletCert233B7.B7 MailletCert233B7.blk rfl)))))))

theorem d_ne : (162254550124411690657717222388310172346218178167234 : Int) ≠ 0 := by
  intro h
  have h' : false = true := congrArg (fun z : Int => Nat.beq z.natAbs 0) h
  exact Bool.noConfusion h'

/-- Every g of length 116 with A g = 0 is zero. -/
theorem kernel (g : List Int) (hg : g.length = 116) (h0 : mv A g = zeros 116) : g = zeros 116 :=
  kernel_zero 116 162254550124411690657717222388310172346218178167234 d_ne A B len cert g hg h0

set_option maxRecDepth 100000 in
theorem delta : deltaOK 232 116 = true := rfl

/-- **Balanced ⇒ pairs for p = 233.** A list with entries in (0, 233) that is balanced for 1 ≤ t ≤ 116
    has as many copies of x as of 233 − x for every 1 ≤ x ≤ 116 (any length). -/
theorem pairs (c : List Nat) (hr : ∀ y, y ∈ c → 0 < y ∧ y < 233)
    (hb : ∀ t, 1 ≤ t → t < 1 + 116 → tsum 233 t c + tsum 233 t c = c.length * 233) :
    (rng 1 116).all (fun x => Nat.beq (cnt x c) (cnt (233 - x) c)) = true :=
  pairs_of_bal 232 116 162254550124411690657717222388310172346218178167234 d_ne A B len cert A_def delta c hr hb

end MailletCert233

#print axioms MailletCert233.A_def
#print axioms MailletCert233.len
#print axioms MailletCert233.cert
#print axioms MailletCert233.d_ne
#print axioms MailletCert233.kernel
#print axioms MailletCert233.delta
#print axioms MailletCert233.pairs
