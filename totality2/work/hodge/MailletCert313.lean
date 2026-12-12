/-
  hodge/MailletCert313.lean — T41 (goals G849b, G849c, G849g): for p = 313 the 156 × 156 matrix A[t][x] = 2⟨t x⟩ − p
  (1 ≤ t, x ≤ 156) is invertible over ℚ: an integer matrix B (assembled from 10 row blocks, hodge/CertSplit2) with
  B · A = d · I, d = 136138352943451422504426766586412020938823691132517594784188630423152197578 (tools/maillet_cert_blk.py). With the finite check deltaOK and hodge/MailletBridge: every
  balanced list with entries in (0, 313) is a union of complementary pairs, at every length. Lean 4 core, rfl.
-/
import hodge.MailletCert313B0
import hodge.MailletCert313B1
import hodge.MailletCert313B2
import hodge.MailletCert313B3
import hodge.MailletCert313B4
import hodge.MailletCert313B5
import hodge.MailletCert313B6
import hodge.MailletCert313B7
import hodge.MailletCert313B8
import hodge.MailletCert313B9

set_option maxHeartbeats 0

namespace MailletCert313
open MailletLin MailletBridge

def A : List (List Int) := MailletCert313D.A
def B : List (List Int) := MailletCert313B0.B0 ++ (MailletCert313B1.B1 ++ (MailletCert313B2.B2 ++ (MailletCert313B3.B3 ++ (MailletCert313B4.B4 ++ (MailletCert313B5.B5 ++ (MailletCert313B6.B6 ++ (MailletCert313B7.B7 ++ (MailletCert313B8.B8 ++ (MailletCert313B9.B9)))))))))

theorem A_def : A = (rng 1 156).map (fun t => rowA (312 + 1) t (rng 1 156)) := rfl
set_option maxRecDepth 100000 in
theorem len : allLen 156 A = true := rfl
set_option maxRecDepth 100000 in
theorem cert : lcs 156 B A = sid 136138352943451422504426766586412020938823691132517594784188630423152197578 156 :=
  CertSplit2.cert_suffix 156 16 (sid 136138352943451422504426766586412020938823691132517594784188630423152197578 156) MailletCert313D.A MailletCert313B0.B0 (MailletCert313B1.B1 ++ (MailletCert313B2.B2 ++ (MailletCert313B3.B3 ++ (MailletCert313B4.B4 ++ (MailletCert313B5.B5 ++ (MailletCert313B6.B6 ++ (MailletCert313B7.B7 ++ (MailletCert313B8.B8 ++ (MailletCert313B9.B9))))))))) MailletCert313B0.blk
    (CertSplit2.cert_suffix 156 16 (List.drop 16 (sid 136138352943451422504426766586412020938823691132517594784188630423152197578 156)) MailletCert313D.A MailletCert313B1.B1 (MailletCert313B2.B2 ++ (MailletCert313B3.B3 ++ (MailletCert313B4.B4 ++ (MailletCert313B5.B5 ++ (MailletCert313B6.B6 ++ (MailletCert313B7.B7 ++ (MailletCert313B8.B8 ++ (MailletCert313B9.B9)))))))) MailletCert313B1.blk
    (CertSplit2.cert_suffix 156 16 (List.drop 16 (List.drop 16 (sid 136138352943451422504426766586412020938823691132517594784188630423152197578 156))) MailletCert313D.A MailletCert313B2.B2 (MailletCert313B3.B3 ++ (MailletCert313B4.B4 ++ (MailletCert313B5.B5 ++ (MailletCert313B6.B6 ++ (MailletCert313B7.B7 ++ (MailletCert313B8.B8 ++ (MailletCert313B9.B9))))))) MailletCert313B2.blk
    (CertSplit2.cert_suffix 156 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 136138352943451422504426766586412020938823691132517594784188630423152197578 156)))) MailletCert313D.A MailletCert313B3.B3 (MailletCert313B4.B4 ++ (MailletCert313B5.B5 ++ (MailletCert313B6.B6 ++ (MailletCert313B7.B7 ++ (MailletCert313B8.B8 ++ (MailletCert313B9.B9)))))) MailletCert313B3.blk
    (CertSplit2.cert_suffix 156 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 136138352943451422504426766586412020938823691132517594784188630423152197578 156))))) MailletCert313D.A MailletCert313B4.B4 (MailletCert313B5.B5 ++ (MailletCert313B6.B6 ++ (MailletCert313B7.B7 ++ (MailletCert313B8.B8 ++ (MailletCert313B9.B9))))) MailletCert313B4.blk
    (CertSplit2.cert_suffix 156 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 136138352943451422504426766586412020938823691132517594784188630423152197578 156)))))) MailletCert313D.A MailletCert313B5.B5 (MailletCert313B6.B6 ++ (MailletCert313B7.B7 ++ (MailletCert313B8.B8 ++ (MailletCert313B9.B9)))) MailletCert313B5.blk
    (CertSplit2.cert_suffix 156 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 136138352943451422504426766586412020938823691132517594784188630423152197578 156))))))) MailletCert313D.A MailletCert313B6.B6 (MailletCert313B7.B7 ++ (MailletCert313B8.B8 ++ (MailletCert313B9.B9))) MailletCert313B6.blk
    (CertSplit2.cert_suffix 156 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 136138352943451422504426766586412020938823691132517594784188630423152197578 156)))))))) MailletCert313D.A MailletCert313B7.B7 (MailletCert313B8.B8 ++ (MailletCert313B9.B9)) MailletCert313B7.blk
    (CertSplit2.cert_suffix 156 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 136138352943451422504426766586412020938823691132517594784188630423152197578 156))))))))) MailletCert313D.A MailletCert313B8.B8 (MailletCert313B9.B9) MailletCert313B8.blk
    (CertSplit2.cert_last 156 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 136138352943451422504426766586412020938823691132517594784188630423152197578 156)))))))))) MailletCert313D.A MailletCert313B9.B9 MailletCert313B9.blk rfl)))))))))

theorem d_ne : (136138352943451422504426766586412020938823691132517594784188630423152197578 : Int) ≠ 0 := by
  intro h
  have h' : false = true := congrArg (fun z : Int => Nat.beq z.natAbs 0) h
  exact Bool.noConfusion h'

/-- Every g of length 156 with A g = 0 is zero. -/
theorem kernel (g : List Int) (hg : g.length = 156) (h0 : mv A g = zeros 156) : g = zeros 156 :=
  kernel_zero 156 136138352943451422504426766586412020938823691132517594784188630423152197578 d_ne A B len cert g hg h0

set_option maxRecDepth 100000 in
theorem delta : deltaOK 312 156 = true := rfl

/-- **Balanced ⇒ pairs for p = 313.** A list with entries in (0, 313) that is balanced for 1 ≤ t ≤ 156
    has as many copies of x as of 313 − x for every 1 ≤ x ≤ 156 (any length). -/
theorem pairs (c : List Nat) (hr : ∀ y, y ∈ c → 0 < y ∧ y < 313)
    (hb : ∀ t, 1 ≤ t → t < 1 + 156 → tsum 313 t c + tsum 313 t c = c.length * 313) :
    (rng 1 156).all (fun x => Nat.beq (cnt x c) (cnt (313 - x) c)) = true :=
  pairs_of_bal 312 156 136138352943451422504426766586412020938823691132517594784188630423152197578 d_ne A B len cert A_def delta c hr hb

end MailletCert313

#print axioms MailletCert313.A_def
#print axioms MailletCert313.len
#print axioms MailletCert313.cert
#print axioms MailletCert313.d_ne
#print axioms MailletCert313.kernel
#print axioms MailletCert313.delta
#print axioms MailletCert313.pairs
