/-
  hodge/MailletCert257.lean — T41 (goals G849b, G849c, G849g): for p = 257 the 128 × 128 matrix A[t][x] = 2⟨t x⟩ − p
  (1 ≤ t, x ≤ 128) is invertible over ℚ: an integer matrix B (assembled from 8 row blocks, hodge/CertSplit2) with
  B · A = d · I, d = 2802577302037484668837044829535765733198881347296354516994 (tools/maillet_cert_blk.py). With the finite check deltaOK and hodge/MailletBridge: every
  balanced list with entries in (0, 257) is a union of complementary pairs, at every length. Lean 4 core, rfl.
-/
import hodge.MailletCert257B0
import hodge.MailletCert257B1
import hodge.MailletCert257B2
import hodge.MailletCert257B3
import hodge.MailletCert257B4
import hodge.MailletCert257B5
import hodge.MailletCert257B6
import hodge.MailletCert257B7

set_option maxHeartbeats 0

namespace MailletCert257
open MailletLin MailletBridge

def A : List (List Int) := MailletCert257D.A
def B : List (List Int) := MailletCert257B0.B0 ++ (MailletCert257B1.B1 ++ (MailletCert257B2.B2 ++ (MailletCert257B3.B3 ++ (MailletCert257B4.B4 ++ (MailletCert257B5.B5 ++ (MailletCert257B6.B6 ++ (MailletCert257B7.B7)))))))

theorem A_def : A = (rng 1 128).map (fun t => rowA (256 + 1) t (rng 1 128)) := rfl
set_option maxRecDepth 100000 in
theorem len : allLen 128 A = true := rfl
set_option maxRecDepth 100000 in
theorem cert : lcs 128 B A = sid 2802577302037484668837044829535765733198881347296354516994 128 :=
  CertSplit2.cert_suffix 128 16 (sid 2802577302037484668837044829535765733198881347296354516994 128) MailletCert257D.A MailletCert257B0.B0 (MailletCert257B1.B1 ++ (MailletCert257B2.B2 ++ (MailletCert257B3.B3 ++ (MailletCert257B4.B4 ++ (MailletCert257B5.B5 ++ (MailletCert257B6.B6 ++ (MailletCert257B7.B7))))))) MailletCert257B0.blk
    (CertSplit2.cert_suffix 128 16 (List.drop 16 (sid 2802577302037484668837044829535765733198881347296354516994 128)) MailletCert257D.A MailletCert257B1.B1 (MailletCert257B2.B2 ++ (MailletCert257B3.B3 ++ (MailletCert257B4.B4 ++ (MailletCert257B5.B5 ++ (MailletCert257B6.B6 ++ (MailletCert257B7.B7)))))) MailletCert257B1.blk
    (CertSplit2.cert_suffix 128 16 (List.drop 16 (List.drop 16 (sid 2802577302037484668837044829535765733198881347296354516994 128))) MailletCert257D.A MailletCert257B2.B2 (MailletCert257B3.B3 ++ (MailletCert257B4.B4 ++ (MailletCert257B5.B5 ++ (MailletCert257B6.B6 ++ (MailletCert257B7.B7))))) MailletCert257B2.blk
    (CertSplit2.cert_suffix 128 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 2802577302037484668837044829535765733198881347296354516994 128)))) MailletCert257D.A MailletCert257B3.B3 (MailletCert257B4.B4 ++ (MailletCert257B5.B5 ++ (MailletCert257B6.B6 ++ (MailletCert257B7.B7)))) MailletCert257B3.blk
    (CertSplit2.cert_suffix 128 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 2802577302037484668837044829535765733198881347296354516994 128))))) MailletCert257D.A MailletCert257B4.B4 (MailletCert257B5.B5 ++ (MailletCert257B6.B6 ++ (MailletCert257B7.B7))) MailletCert257B4.blk
    (CertSplit2.cert_suffix 128 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 2802577302037484668837044829535765733198881347296354516994 128)))))) MailletCert257D.A MailletCert257B5.B5 (MailletCert257B6.B6 ++ (MailletCert257B7.B7)) MailletCert257B5.blk
    (CertSplit2.cert_suffix 128 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 2802577302037484668837044829535765733198881347296354516994 128))))))) MailletCert257D.A MailletCert257B6.B6 (MailletCert257B7.B7) MailletCert257B6.blk
    (CertSplit2.cert_last 128 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 2802577302037484668837044829535765733198881347296354516994 128)))))))) MailletCert257D.A MailletCert257B7.B7 MailletCert257B7.blk rfl)))))))

theorem d_ne : (2802577302037484668837044829535765733198881347296354516994 : Int) ≠ 0 := by
  intro h
  have h' : false = true := congrArg (fun z : Int => Nat.beq z.natAbs 0) h
  exact Bool.noConfusion h'

/-- Every g of length 128 with A g = 0 is zero. -/
theorem kernel (g : List Int) (hg : g.length = 128) (h0 : mv A g = zeros 128) : g = zeros 128 :=
  kernel_zero 128 2802577302037484668837044829535765733198881347296354516994 d_ne A B len cert g hg h0

set_option maxRecDepth 100000 in
theorem delta : deltaOK 256 128 = true := rfl

/-- **Balanced ⇒ pairs for p = 257.** A list with entries in (0, 257) that is balanced for 1 ≤ t ≤ 128
    has as many copies of x as of 257 − x for every 1 ≤ x ≤ 128 (any length). -/
theorem pairs (c : List Nat) (hr : ∀ y, y ∈ c → 0 < y ∧ y < 257)
    (hb : ∀ t, 1 ≤ t → t < 1 + 128 → tsum 257 t c + tsum 257 t c = c.length * 257) :
    (rng 1 128).all (fun x => Nat.beq (cnt x c) (cnt (257 - x) c)) = true :=
  pairs_of_bal 256 128 2802577302037484668837044829535765733198881347296354516994 d_ne A B len cert A_def delta c hr hb

end MailletCert257

#print axioms MailletCert257.A_def
#print axioms MailletCert257.len
#print axioms MailletCert257.cert
#print axioms MailletCert257.d_ne
#print axioms MailletCert257.kernel
#print axioms MailletCert257.delta
#print axioms MailletCert257.pairs
