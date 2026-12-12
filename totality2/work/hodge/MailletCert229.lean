/-
  hodge/MailletCert229.lean — T41 (goals G849b, G849c, G849g): for p = 229 the 114 × 114 matrix A[t][x] = 2⟨t x⟩ − p
  (1 ≤ t, x ≤ 114) is invertible over ℚ: an integer matrix B (assembled from 8 row blocks, hodge/CertSplit2) with
  B · A = d · I, d = 5008116668187980594080645785921792679045022828666 (tools/maillet_cert_blk.py). With the finite check deltaOK and hodge/MailletBridge: every
  balanced list with entries in (0, 229) is a union of complementary pairs, at every length. Lean 4 core, rfl.
-/
import hodge.MailletCert229B0
import hodge.MailletCert229B1
import hodge.MailletCert229B2
import hodge.MailletCert229B3
import hodge.MailletCert229B4
import hodge.MailletCert229B5
import hodge.MailletCert229B6
import hodge.MailletCert229B7

set_option maxHeartbeats 0

namespace MailletCert229
open MailletLin MailletBridge

def A : List (List Int) := MailletCert229D.A
def B : List (List Int) := MailletCert229B0.B0 ++ (MailletCert229B1.B1 ++ (MailletCert229B2.B2 ++ (MailletCert229B3.B3 ++ (MailletCert229B4.B4 ++ (MailletCert229B5.B5 ++ (MailletCert229B6.B6 ++ (MailletCert229B7.B7)))))))

theorem A_def : A = (rng 1 114).map (fun t => rowA (228 + 1) t (rng 1 114)) := rfl
set_option maxRecDepth 100000 in
theorem len : allLen 114 A = true := rfl
set_option maxRecDepth 100000 in
theorem cert : lcs 114 B A = sid 5008116668187980594080645785921792679045022828666 114 :=
  CertSplit2.cert_suffix 114 16 (sid 5008116668187980594080645785921792679045022828666 114) MailletCert229D.A MailletCert229B0.B0 (MailletCert229B1.B1 ++ (MailletCert229B2.B2 ++ (MailletCert229B3.B3 ++ (MailletCert229B4.B4 ++ (MailletCert229B5.B5 ++ (MailletCert229B6.B6 ++ (MailletCert229B7.B7))))))) MailletCert229B0.blk
    (CertSplit2.cert_suffix 114 16 (List.drop 16 (sid 5008116668187980594080645785921792679045022828666 114)) MailletCert229D.A MailletCert229B1.B1 (MailletCert229B2.B2 ++ (MailletCert229B3.B3 ++ (MailletCert229B4.B4 ++ (MailletCert229B5.B5 ++ (MailletCert229B6.B6 ++ (MailletCert229B7.B7)))))) MailletCert229B1.blk
    (CertSplit2.cert_suffix 114 16 (List.drop 16 (List.drop 16 (sid 5008116668187980594080645785921792679045022828666 114))) MailletCert229D.A MailletCert229B2.B2 (MailletCert229B3.B3 ++ (MailletCert229B4.B4 ++ (MailletCert229B5.B5 ++ (MailletCert229B6.B6 ++ (MailletCert229B7.B7))))) MailletCert229B2.blk
    (CertSplit2.cert_suffix 114 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 5008116668187980594080645785921792679045022828666 114)))) MailletCert229D.A MailletCert229B3.B3 (MailletCert229B4.B4 ++ (MailletCert229B5.B5 ++ (MailletCert229B6.B6 ++ (MailletCert229B7.B7)))) MailletCert229B3.blk
    (CertSplit2.cert_suffix 114 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 5008116668187980594080645785921792679045022828666 114))))) MailletCert229D.A MailletCert229B4.B4 (MailletCert229B5.B5 ++ (MailletCert229B6.B6 ++ (MailletCert229B7.B7))) MailletCert229B4.blk
    (CertSplit2.cert_suffix 114 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 5008116668187980594080645785921792679045022828666 114)))))) MailletCert229D.A MailletCert229B5.B5 (MailletCert229B6.B6 ++ (MailletCert229B7.B7)) MailletCert229B5.blk
    (CertSplit2.cert_suffix 114 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 5008116668187980594080645785921792679045022828666 114))))))) MailletCert229D.A MailletCert229B6.B6 (MailletCert229B7.B7) MailletCert229B6.blk
    (CertSplit2.cert_last 114 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 5008116668187980594080645785921792679045022828666 114)))))))) MailletCert229D.A MailletCert229B7.B7 MailletCert229B7.blk rfl)))))))

theorem d_ne : (5008116668187980594080645785921792679045022828666 : Int) ≠ 0 := by
  intro h
  have h' : false = true := congrArg (fun z : Int => Nat.beq z.natAbs 0) h
  exact Bool.noConfusion h'

/-- Every g of length 114 with A g = 0 is zero. -/
theorem kernel (g : List Int) (hg : g.length = 114) (h0 : mv A g = zeros 114) : g = zeros 114 :=
  kernel_zero 114 5008116668187980594080645785921792679045022828666 d_ne A B len cert g hg h0

set_option maxRecDepth 100000 in
theorem delta : deltaOK 228 114 = true := rfl

/-- **Balanced ⇒ pairs for p = 229.** A list with entries in (0, 229) that is balanced for 1 ≤ t ≤ 114
    has as many copies of x as of 229 − x for every 1 ≤ x ≤ 114 (any length). -/
theorem pairs (c : List Nat) (hr : ∀ y, y ∈ c → 0 < y ∧ y < 229)
    (hb : ∀ t, 1 ≤ t → t < 1 + 114 → tsum 229 t c + tsum 229 t c = c.length * 229) :
    (rng 1 114).all (fun x => Nat.beq (cnt x c) (cnt (229 - x) c)) = true :=
  pairs_of_bal 228 114 5008116668187980594080645785921792679045022828666 d_ne A B len cert A_def delta c hr hb

end MailletCert229

#print axioms MailletCert229.A_def
#print axioms MailletCert229.len
#print axioms MailletCert229.cert
#print axioms MailletCert229.d_ne
#print axioms MailletCert229.kernel
#print axioms MailletCert229.delta
#print axioms MailletCert229.pairs
