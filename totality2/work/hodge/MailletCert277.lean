/-
  hodge/MailletCert277.lean — T41 (goals G849b, G849c, G849g): for p = 277 the 138 × 138 matrix A[t][x] = 2⟨t x⟩ − p
  (1 ≤ t, x ≤ 138) is invertible over ℚ: an integer matrix B (assembled from 9 row blocks, hodge/CertSplit2) with
  B · A = d · I, d = 24071037139313730792342560339400971650816381327512643623334988 (tools/maillet_cert_blk.py). With the finite check deltaOK and hodge/MailletBridge: every
  balanced list with entries in (0, 277) is a union of complementary pairs, at every length. Lean 4 core, rfl.
-/
import hodge.MailletCert277B0
import hodge.MailletCert277B1
import hodge.MailletCert277B2
import hodge.MailletCert277B3
import hodge.MailletCert277B4
import hodge.MailletCert277B5
import hodge.MailletCert277B6
import hodge.MailletCert277B7
import hodge.MailletCert277B8

set_option maxHeartbeats 0

namespace MailletCert277
open MailletLin MailletBridge

def A : List (List Int) := MailletCert277D.A
def B : List (List Int) := MailletCert277B0.B0 ++ (MailletCert277B1.B1 ++ (MailletCert277B2.B2 ++ (MailletCert277B3.B3 ++ (MailletCert277B4.B4 ++ (MailletCert277B5.B5 ++ (MailletCert277B6.B6 ++ (MailletCert277B7.B7 ++ (MailletCert277B8.B8))))))))

theorem A_def : A = (rng 1 138).map (fun t => rowA (276 + 1) t (rng 1 138)) := rfl
set_option maxRecDepth 100000 in
theorem len : allLen 138 A = true := rfl
set_option maxRecDepth 100000 in
theorem cert : lcs 138 B A = sid 24071037139313730792342560339400971650816381327512643623334988 138 :=
  CertSplit2.cert_suffix 138 16 (sid 24071037139313730792342560339400971650816381327512643623334988 138) MailletCert277D.A MailletCert277B0.B0 (MailletCert277B1.B1 ++ (MailletCert277B2.B2 ++ (MailletCert277B3.B3 ++ (MailletCert277B4.B4 ++ (MailletCert277B5.B5 ++ (MailletCert277B6.B6 ++ (MailletCert277B7.B7 ++ (MailletCert277B8.B8)))))))) MailletCert277B0.blk
    (CertSplit2.cert_suffix 138 16 (List.drop 16 (sid 24071037139313730792342560339400971650816381327512643623334988 138)) MailletCert277D.A MailletCert277B1.B1 (MailletCert277B2.B2 ++ (MailletCert277B3.B3 ++ (MailletCert277B4.B4 ++ (MailletCert277B5.B5 ++ (MailletCert277B6.B6 ++ (MailletCert277B7.B7 ++ (MailletCert277B8.B8))))))) MailletCert277B1.blk
    (CertSplit2.cert_suffix 138 16 (List.drop 16 (List.drop 16 (sid 24071037139313730792342560339400971650816381327512643623334988 138))) MailletCert277D.A MailletCert277B2.B2 (MailletCert277B3.B3 ++ (MailletCert277B4.B4 ++ (MailletCert277B5.B5 ++ (MailletCert277B6.B6 ++ (MailletCert277B7.B7 ++ (MailletCert277B8.B8)))))) MailletCert277B2.blk
    (CertSplit2.cert_suffix 138 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 24071037139313730792342560339400971650816381327512643623334988 138)))) MailletCert277D.A MailletCert277B3.B3 (MailletCert277B4.B4 ++ (MailletCert277B5.B5 ++ (MailletCert277B6.B6 ++ (MailletCert277B7.B7 ++ (MailletCert277B8.B8))))) MailletCert277B3.blk
    (CertSplit2.cert_suffix 138 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 24071037139313730792342560339400971650816381327512643623334988 138))))) MailletCert277D.A MailletCert277B4.B4 (MailletCert277B5.B5 ++ (MailletCert277B6.B6 ++ (MailletCert277B7.B7 ++ (MailletCert277B8.B8)))) MailletCert277B4.blk
    (CertSplit2.cert_suffix 138 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 24071037139313730792342560339400971650816381327512643623334988 138)))))) MailletCert277D.A MailletCert277B5.B5 (MailletCert277B6.B6 ++ (MailletCert277B7.B7 ++ (MailletCert277B8.B8))) MailletCert277B5.blk
    (CertSplit2.cert_suffix 138 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 24071037139313730792342560339400971650816381327512643623334988 138))))))) MailletCert277D.A MailletCert277B6.B6 (MailletCert277B7.B7 ++ (MailletCert277B8.B8)) MailletCert277B6.blk
    (CertSplit2.cert_suffix 138 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 24071037139313730792342560339400971650816381327512643623334988 138)))))))) MailletCert277D.A MailletCert277B7.B7 (MailletCert277B8.B8) MailletCert277B7.blk
    (CertSplit2.cert_last 138 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 24071037139313730792342560339400971650816381327512643623334988 138))))))))) MailletCert277D.A MailletCert277B8.B8 MailletCert277B8.blk rfl))))))))

theorem d_ne : (24071037139313730792342560339400971650816381327512643623334988 : Int) ≠ 0 := by
  intro h
  have h' : false = true := congrArg (fun z : Int => Nat.beq z.natAbs 0) h
  exact Bool.noConfusion h'

/-- Every g of length 138 with A g = 0 is zero. -/
theorem kernel (g : List Int) (hg : g.length = 138) (h0 : mv A g = zeros 138) : g = zeros 138 :=
  kernel_zero 138 24071037139313730792342560339400971650816381327512643623334988 d_ne A B len cert g hg h0

set_option maxRecDepth 100000 in
theorem delta : deltaOK 276 138 = true := rfl

/-- **Balanced ⇒ pairs for p = 277.** A list with entries in (0, 277) that is balanced for 1 ≤ t ≤ 138
    has as many copies of x as of 277 − x for every 1 ≤ x ≤ 138 (any length). -/
theorem pairs (c : List Nat) (hr : ∀ y, y ∈ c → 0 < y ∧ y < 277)
    (hb : ∀ t, 1 ≤ t → t < 1 + 138 → tsum 277 t c + tsum 277 t c = c.length * 277) :
    (rng 1 138).all (fun x => Nat.beq (cnt x c) (cnt (277 - x) c)) = true :=
  pairs_of_bal 276 138 24071037139313730792342560339400971650816381327512643623334988 d_ne A B len cert A_def delta c hr hb

end MailletCert277

#print axioms MailletCert277.A_def
#print axioms MailletCert277.len
#print axioms MailletCert277.cert
#print axioms MailletCert277.d_ne
#print axioms MailletCert277.kernel
#print axioms MailletCert277.delta
#print axioms MailletCert277.pairs
