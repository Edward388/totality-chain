/-
  hodge/MailletCert271.lean — T41 (goals G849b, G849c, G849g): for p = 271 the 135 × 135 matrix A[t][x] = 2⟨t x⟩ − p
  (1 ≤ t, x ≤ 135) is invertible over ℚ: an integer matrix B (assembled from 9 row blocks, hodge/CertSplit2) with
  B · A = d · I, d = 73121870211406035300436173259383138207285714936036836654569054 (tools/maillet_cert_blk.py). With the finite check deltaOK and hodge/MailletBridge: every
  balanced list with entries in (0, 271) is a union of complementary pairs, at every length. Lean 4 core, rfl.
-/
import hodge.MailletCert271B0
import hodge.MailletCert271B1
import hodge.MailletCert271B2
import hodge.MailletCert271B3
import hodge.MailletCert271B4
import hodge.MailletCert271B5
import hodge.MailletCert271B6
import hodge.MailletCert271B7
import hodge.MailletCert271B8

set_option maxHeartbeats 0

namespace MailletCert271
open MailletLin MailletBridge

def A : List (List Int) := MailletCert271D.A
def B : List (List Int) := MailletCert271B0.B0 ++ (MailletCert271B1.B1 ++ (MailletCert271B2.B2 ++ (MailletCert271B3.B3 ++ (MailletCert271B4.B4 ++ (MailletCert271B5.B5 ++ (MailletCert271B6.B6 ++ (MailletCert271B7.B7 ++ (MailletCert271B8.B8))))))))

theorem A_def : A = (rng 1 135).map (fun t => rowA (270 + 1) t (rng 1 135)) := rfl
set_option maxRecDepth 100000 in
theorem len : allLen 135 A = true := rfl
set_option maxRecDepth 100000 in
theorem cert : lcs 135 B A = sid 73121870211406035300436173259383138207285714936036836654569054 135 :=
  CertSplit2.cert_suffix 135 16 (sid 73121870211406035300436173259383138207285714936036836654569054 135) MailletCert271D.A MailletCert271B0.B0 (MailletCert271B1.B1 ++ (MailletCert271B2.B2 ++ (MailletCert271B3.B3 ++ (MailletCert271B4.B4 ++ (MailletCert271B5.B5 ++ (MailletCert271B6.B6 ++ (MailletCert271B7.B7 ++ (MailletCert271B8.B8)))))))) MailletCert271B0.blk
    (CertSplit2.cert_suffix 135 16 (List.drop 16 (sid 73121870211406035300436173259383138207285714936036836654569054 135)) MailletCert271D.A MailletCert271B1.B1 (MailletCert271B2.B2 ++ (MailletCert271B3.B3 ++ (MailletCert271B4.B4 ++ (MailletCert271B5.B5 ++ (MailletCert271B6.B6 ++ (MailletCert271B7.B7 ++ (MailletCert271B8.B8))))))) MailletCert271B1.blk
    (CertSplit2.cert_suffix 135 16 (List.drop 16 (List.drop 16 (sid 73121870211406035300436173259383138207285714936036836654569054 135))) MailletCert271D.A MailletCert271B2.B2 (MailletCert271B3.B3 ++ (MailletCert271B4.B4 ++ (MailletCert271B5.B5 ++ (MailletCert271B6.B6 ++ (MailletCert271B7.B7 ++ (MailletCert271B8.B8)))))) MailletCert271B2.blk
    (CertSplit2.cert_suffix 135 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 73121870211406035300436173259383138207285714936036836654569054 135)))) MailletCert271D.A MailletCert271B3.B3 (MailletCert271B4.B4 ++ (MailletCert271B5.B5 ++ (MailletCert271B6.B6 ++ (MailletCert271B7.B7 ++ (MailletCert271B8.B8))))) MailletCert271B3.blk
    (CertSplit2.cert_suffix 135 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 73121870211406035300436173259383138207285714936036836654569054 135))))) MailletCert271D.A MailletCert271B4.B4 (MailletCert271B5.B5 ++ (MailletCert271B6.B6 ++ (MailletCert271B7.B7 ++ (MailletCert271B8.B8)))) MailletCert271B4.blk
    (CertSplit2.cert_suffix 135 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 73121870211406035300436173259383138207285714936036836654569054 135)))))) MailletCert271D.A MailletCert271B5.B5 (MailletCert271B6.B6 ++ (MailletCert271B7.B7 ++ (MailletCert271B8.B8))) MailletCert271B5.blk
    (CertSplit2.cert_suffix 135 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 73121870211406035300436173259383138207285714936036836654569054 135))))))) MailletCert271D.A MailletCert271B6.B6 (MailletCert271B7.B7 ++ (MailletCert271B8.B8)) MailletCert271B6.blk
    (CertSplit2.cert_suffix 135 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 73121870211406035300436173259383138207285714936036836654569054 135)))))))) MailletCert271D.A MailletCert271B7.B7 (MailletCert271B8.B8) MailletCert271B7.blk
    (CertSplit2.cert_last 135 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 73121870211406035300436173259383138207285714936036836654569054 135))))))))) MailletCert271D.A MailletCert271B8.B8 MailletCert271B8.blk rfl))))))))

theorem d_ne : (73121870211406035300436173259383138207285714936036836654569054 : Int) ≠ 0 := by
  intro h
  have h' : false = true := congrArg (fun z : Int => Nat.beq z.natAbs 0) h
  exact Bool.noConfusion h'

/-- Every g of length 135 with A g = 0 is zero. -/
theorem kernel (g : List Int) (hg : g.length = 135) (h0 : mv A g = zeros 135) : g = zeros 135 :=
  kernel_zero 135 73121870211406035300436173259383138207285714936036836654569054 d_ne A B len cert g hg h0

set_option maxRecDepth 100000 in
theorem delta : deltaOK 270 135 = true := rfl

/-- **Balanced ⇒ pairs for p = 271.** A list with entries in (0, 271) that is balanced for 1 ≤ t ≤ 135
    has as many copies of x as of 271 − x for every 1 ≤ x ≤ 135 (any length). -/
theorem pairs (c : List Nat) (hr : ∀ y, y ∈ c → 0 < y ∧ y < 271)
    (hb : ∀ t, 1 ≤ t → t < 1 + 135 → tsum 271 t c + tsum 271 t c = c.length * 271) :
    (rng 1 135).all (fun x => Nat.beq (cnt x c) (cnt (271 - x) c)) = true :=
  pairs_of_bal 270 135 73121870211406035300436173259383138207285714936036836654569054 d_ne A B len cert A_def delta c hr hb

end MailletCert271

#print axioms MailletCert271.A_def
#print axioms MailletCert271.len
#print axioms MailletCert271.cert
#print axioms MailletCert271.d_ne
#print axioms MailletCert271.kernel
#print axioms MailletCert271.delta
#print axioms MailletCert271.pairs
