/-
  hodge/MailletCert251.lean — T41 (goals G849b, G849c, G849g): for p = 251 the 125 × 125 matrix A[t][x] = 2⟨t x⟩ − p
  (1 ≤ t, x ≤ 125) is invertible over ℚ: an integer matrix B (assembled from 8 row blocks, hodge/CertSplit2) with
  B · A = d · I, d = 47925529190601428363217944365194761811196949433876721154 (tools/maillet_cert_blk.py). With the finite check deltaOK and hodge/MailletBridge: every
  balanced list with entries in (0, 251) is a union of complementary pairs, at every length. Lean 4 core, rfl.
-/
import hodge.MailletCert251B0
import hodge.MailletCert251B1
import hodge.MailletCert251B2
import hodge.MailletCert251B3
import hodge.MailletCert251B4
import hodge.MailletCert251B5
import hodge.MailletCert251B6
import hodge.MailletCert251B7

set_option maxHeartbeats 0

namespace MailletCert251
open MailletLin MailletBridge

def A : List (List Int) := MailletCert251D.A
def B : List (List Int) := MailletCert251B0.B0 ++ (MailletCert251B1.B1 ++ (MailletCert251B2.B2 ++ (MailletCert251B3.B3 ++ (MailletCert251B4.B4 ++ (MailletCert251B5.B5 ++ (MailletCert251B6.B6 ++ (MailletCert251B7.B7)))))))

theorem A_def : A = (rng 1 125).map (fun t => rowA (250 + 1) t (rng 1 125)) := rfl
set_option maxRecDepth 100000 in
theorem len : allLen 125 A = true := rfl
set_option maxRecDepth 100000 in
theorem cert : lcs 125 B A = sid 47925529190601428363217944365194761811196949433876721154 125 :=
  CertSplit2.cert_suffix 125 16 (sid 47925529190601428363217944365194761811196949433876721154 125) MailletCert251D.A MailletCert251B0.B0 (MailletCert251B1.B1 ++ (MailletCert251B2.B2 ++ (MailletCert251B3.B3 ++ (MailletCert251B4.B4 ++ (MailletCert251B5.B5 ++ (MailletCert251B6.B6 ++ (MailletCert251B7.B7))))))) MailletCert251B0.blk
    (CertSplit2.cert_suffix 125 16 (List.drop 16 (sid 47925529190601428363217944365194761811196949433876721154 125)) MailletCert251D.A MailletCert251B1.B1 (MailletCert251B2.B2 ++ (MailletCert251B3.B3 ++ (MailletCert251B4.B4 ++ (MailletCert251B5.B5 ++ (MailletCert251B6.B6 ++ (MailletCert251B7.B7)))))) MailletCert251B1.blk
    (CertSplit2.cert_suffix 125 16 (List.drop 16 (List.drop 16 (sid 47925529190601428363217944365194761811196949433876721154 125))) MailletCert251D.A MailletCert251B2.B2 (MailletCert251B3.B3 ++ (MailletCert251B4.B4 ++ (MailletCert251B5.B5 ++ (MailletCert251B6.B6 ++ (MailletCert251B7.B7))))) MailletCert251B2.blk
    (CertSplit2.cert_suffix 125 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 47925529190601428363217944365194761811196949433876721154 125)))) MailletCert251D.A MailletCert251B3.B3 (MailletCert251B4.B4 ++ (MailletCert251B5.B5 ++ (MailletCert251B6.B6 ++ (MailletCert251B7.B7)))) MailletCert251B3.blk
    (CertSplit2.cert_suffix 125 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 47925529190601428363217944365194761811196949433876721154 125))))) MailletCert251D.A MailletCert251B4.B4 (MailletCert251B5.B5 ++ (MailletCert251B6.B6 ++ (MailletCert251B7.B7))) MailletCert251B4.blk
    (CertSplit2.cert_suffix 125 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 47925529190601428363217944365194761811196949433876721154 125)))))) MailletCert251D.A MailletCert251B5.B5 (MailletCert251B6.B6 ++ (MailletCert251B7.B7)) MailletCert251B5.blk
    (CertSplit2.cert_suffix 125 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 47925529190601428363217944365194761811196949433876721154 125))))))) MailletCert251D.A MailletCert251B6.B6 (MailletCert251B7.B7) MailletCert251B6.blk
    (CertSplit2.cert_last 125 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 47925529190601428363217944365194761811196949433876721154 125)))))))) MailletCert251D.A MailletCert251B7.B7 MailletCert251B7.blk rfl)))))))

theorem d_ne : (47925529190601428363217944365194761811196949433876721154 : Int) ≠ 0 := by
  intro h
  have h' : false = true := congrArg (fun z : Int => Nat.beq z.natAbs 0) h
  exact Bool.noConfusion h'

/-- Every g of length 125 with A g = 0 is zero. -/
theorem kernel (g : List Int) (hg : g.length = 125) (h0 : mv A g = zeros 125) : g = zeros 125 :=
  kernel_zero 125 47925529190601428363217944365194761811196949433876721154 d_ne A B len cert g hg h0

set_option maxRecDepth 100000 in
theorem delta : deltaOK 250 125 = true := rfl

/-- **Balanced ⇒ pairs for p = 251.** A list with entries in (0, 251) that is balanced for 1 ≤ t ≤ 125
    has as many copies of x as of 251 − x for every 1 ≤ x ≤ 125 (any length). -/
theorem pairs (c : List Nat) (hr : ∀ y, y ∈ c → 0 < y ∧ y < 251)
    (hb : ∀ t, 1 ≤ t → t < 1 + 125 → tsum 251 t c + tsum 251 t c = c.length * 251) :
    (rng 1 125).all (fun x => Nat.beq (cnt x c) (cnt (251 - x) c)) = true :=
  pairs_of_bal 250 125 47925529190601428363217944365194761811196949433876721154 d_ne A B len cert A_def delta c hr hb

end MailletCert251

#print axioms MailletCert251.A_def
#print axioms MailletCert251.len
#print axioms MailletCert251.cert
#print axioms MailletCert251.d_ne
#print axioms MailletCert251.kernel
#print axioms MailletCert251.delta
#print axioms MailletCert251.pairs
