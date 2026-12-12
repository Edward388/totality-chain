/-
  hodge/MailletCert241.lean — T41 (goals G849b, G849c, G849g): for p = 241 the 120 × 120 matrix A[t][x] = 2⟨t x⟩ − p
  (1 ≤ t, x ≤ 120) is invertible over ℚ: an integer matrix B (assembled from 8 row blocks, hodge/CertSplit2) with
  B · A = d · I, d = 762599387399977170463882415168853700119560241798142 (tools/maillet_cert_blk.py). With the finite check deltaOK and hodge/MailletBridge: every
  balanced list with entries in (0, 241) is a union of complementary pairs, at every length. Lean 4 core, rfl.
-/
import hodge.MailletCert241B0
import hodge.MailletCert241B1
import hodge.MailletCert241B2
import hodge.MailletCert241B3
import hodge.MailletCert241B4
import hodge.MailletCert241B5
import hodge.MailletCert241B6
import hodge.MailletCert241B7

set_option maxHeartbeats 0

namespace MailletCert241
open MailletLin MailletBridge

def A : List (List Int) := MailletCert241D.A
def B : List (List Int) := MailletCert241B0.B0 ++ (MailletCert241B1.B1 ++ (MailletCert241B2.B2 ++ (MailletCert241B3.B3 ++ (MailletCert241B4.B4 ++ (MailletCert241B5.B5 ++ (MailletCert241B6.B6 ++ (MailletCert241B7.B7)))))))

theorem A_def : A = (rng 1 120).map (fun t => rowA (240 + 1) t (rng 1 120)) := rfl
set_option maxRecDepth 100000 in
theorem len : allLen 120 A = true := rfl
set_option maxRecDepth 100000 in
theorem cert : lcs 120 B A = sid 762599387399977170463882415168853700119560241798142 120 :=
  CertSplit2.cert_suffix 120 16 (sid 762599387399977170463882415168853700119560241798142 120) MailletCert241D.A MailletCert241B0.B0 (MailletCert241B1.B1 ++ (MailletCert241B2.B2 ++ (MailletCert241B3.B3 ++ (MailletCert241B4.B4 ++ (MailletCert241B5.B5 ++ (MailletCert241B6.B6 ++ (MailletCert241B7.B7))))))) MailletCert241B0.blk
    (CertSplit2.cert_suffix 120 16 (List.drop 16 (sid 762599387399977170463882415168853700119560241798142 120)) MailletCert241D.A MailletCert241B1.B1 (MailletCert241B2.B2 ++ (MailletCert241B3.B3 ++ (MailletCert241B4.B4 ++ (MailletCert241B5.B5 ++ (MailletCert241B6.B6 ++ (MailletCert241B7.B7)))))) MailletCert241B1.blk
    (CertSplit2.cert_suffix 120 16 (List.drop 16 (List.drop 16 (sid 762599387399977170463882415168853700119560241798142 120))) MailletCert241D.A MailletCert241B2.B2 (MailletCert241B3.B3 ++ (MailletCert241B4.B4 ++ (MailletCert241B5.B5 ++ (MailletCert241B6.B6 ++ (MailletCert241B7.B7))))) MailletCert241B2.blk
    (CertSplit2.cert_suffix 120 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 762599387399977170463882415168853700119560241798142 120)))) MailletCert241D.A MailletCert241B3.B3 (MailletCert241B4.B4 ++ (MailletCert241B5.B5 ++ (MailletCert241B6.B6 ++ (MailletCert241B7.B7)))) MailletCert241B3.blk
    (CertSplit2.cert_suffix 120 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 762599387399977170463882415168853700119560241798142 120))))) MailletCert241D.A MailletCert241B4.B4 (MailletCert241B5.B5 ++ (MailletCert241B6.B6 ++ (MailletCert241B7.B7))) MailletCert241B4.blk
    (CertSplit2.cert_suffix 120 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 762599387399977170463882415168853700119560241798142 120)))))) MailletCert241D.A MailletCert241B5.B5 (MailletCert241B6.B6 ++ (MailletCert241B7.B7)) MailletCert241B5.blk
    (CertSplit2.cert_suffix 120 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 762599387399977170463882415168853700119560241798142 120))))))) MailletCert241D.A MailletCert241B6.B6 (MailletCert241B7.B7) MailletCert241B6.blk
    (CertSplit2.cert_last 120 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 762599387399977170463882415168853700119560241798142 120)))))))) MailletCert241D.A MailletCert241B7.B7 MailletCert241B7.blk rfl)))))))

theorem d_ne : (762599387399977170463882415168853700119560241798142 : Int) ≠ 0 := by
  intro h
  have h' : false = true := congrArg (fun z : Int => Nat.beq z.natAbs 0) h
  exact Bool.noConfusion h'

/-- Every g of length 120 with A g = 0 is zero. -/
theorem kernel (g : List Int) (hg : g.length = 120) (h0 : mv A g = zeros 120) : g = zeros 120 :=
  kernel_zero 120 762599387399977170463882415168853700119560241798142 d_ne A B len cert g hg h0

set_option maxRecDepth 100000 in
theorem delta : deltaOK 240 120 = true := rfl

/-- **Balanced ⇒ pairs for p = 241.** A list with entries in (0, 241) that is balanced for 1 ≤ t ≤ 120
    has as many copies of x as of 241 − x for every 1 ≤ x ≤ 120 (any length). -/
theorem pairs (c : List Nat) (hr : ∀ y, y ∈ c → 0 < y ∧ y < 241)
    (hb : ∀ t, 1 ≤ t → t < 1 + 120 → tsum 241 t c + tsum 241 t c = c.length * 241) :
    (rng 1 120).all (fun x => Nat.beq (cnt x c) (cnt (241 - x) c)) = true :=
  pairs_of_bal 240 120 762599387399977170463882415168853700119560241798142 d_ne A B len cert A_def delta c hr hb

end MailletCert241

#print axioms MailletCert241.A_def
#print axioms MailletCert241.len
#print axioms MailletCert241.cert
#print axioms MailletCert241.d_ne
#print axioms MailletCert241.kernel
#print axioms MailletCert241.delta
#print axioms MailletCert241.pairs
