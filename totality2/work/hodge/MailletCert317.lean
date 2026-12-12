/-
  hodge/MailletCert317.lean — T41 (goals G849b, G849c, G849g): for p = 317 the 158 × 158 matrix A[t][x] = 2⟨t x⟩ − p
  (1 ≤ t, x ≤ 158) is invertible over ℚ: an integer matrix B (assembled from 10 row blocks, hodge/CertSplit2) with
  B · A = d · I, d = 95976056724214439433487596497262217170356368702525096429887221190457549320626 (tools/maillet_cert_blk.py). With the finite check deltaOK and hodge/MailletBridge: every
  balanced list with entries in (0, 317) is a union of complementary pairs, at every length. Lean 4 core, rfl.
-/
import hodge.MailletCert317B0
import hodge.MailletCert317B1
import hodge.MailletCert317B2
import hodge.MailletCert317B3
import hodge.MailletCert317B4
import hodge.MailletCert317B5
import hodge.MailletCert317B6
import hodge.MailletCert317B7
import hodge.MailletCert317B8
import hodge.MailletCert317B9

set_option maxHeartbeats 0

namespace MailletCert317
open MailletLin MailletBridge

def A : List (List Int) := MailletCert317D.A
def B : List (List Int) := MailletCert317B0.B0 ++ (MailletCert317B1.B1 ++ (MailletCert317B2.B2 ++ (MailletCert317B3.B3 ++ (MailletCert317B4.B4 ++ (MailletCert317B5.B5 ++ (MailletCert317B6.B6 ++ (MailletCert317B7.B7 ++ (MailletCert317B8.B8 ++ (MailletCert317B9.B9)))))))))

theorem A_def : A = (rng 1 158).map (fun t => rowA (316 + 1) t (rng 1 158)) := rfl
set_option maxRecDepth 100000 in
theorem len : allLen 158 A = true := rfl
set_option maxRecDepth 100000 in
theorem cert : lcs 158 B A = sid 95976056724214439433487596497262217170356368702525096429887221190457549320626 158 :=
  CertSplit2.cert_suffix 158 16 (sid 95976056724214439433487596497262217170356368702525096429887221190457549320626 158) MailletCert317D.A MailletCert317B0.B0 (MailletCert317B1.B1 ++ (MailletCert317B2.B2 ++ (MailletCert317B3.B3 ++ (MailletCert317B4.B4 ++ (MailletCert317B5.B5 ++ (MailletCert317B6.B6 ++ (MailletCert317B7.B7 ++ (MailletCert317B8.B8 ++ (MailletCert317B9.B9))))))))) MailletCert317B0.blk
    (CertSplit2.cert_suffix 158 16 (List.drop 16 (sid 95976056724214439433487596497262217170356368702525096429887221190457549320626 158)) MailletCert317D.A MailletCert317B1.B1 (MailletCert317B2.B2 ++ (MailletCert317B3.B3 ++ (MailletCert317B4.B4 ++ (MailletCert317B5.B5 ++ (MailletCert317B6.B6 ++ (MailletCert317B7.B7 ++ (MailletCert317B8.B8 ++ (MailletCert317B9.B9)))))))) MailletCert317B1.blk
    (CertSplit2.cert_suffix 158 16 (List.drop 16 (List.drop 16 (sid 95976056724214439433487596497262217170356368702525096429887221190457549320626 158))) MailletCert317D.A MailletCert317B2.B2 (MailletCert317B3.B3 ++ (MailletCert317B4.B4 ++ (MailletCert317B5.B5 ++ (MailletCert317B6.B6 ++ (MailletCert317B7.B7 ++ (MailletCert317B8.B8 ++ (MailletCert317B9.B9))))))) MailletCert317B2.blk
    (CertSplit2.cert_suffix 158 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 95976056724214439433487596497262217170356368702525096429887221190457549320626 158)))) MailletCert317D.A MailletCert317B3.B3 (MailletCert317B4.B4 ++ (MailletCert317B5.B5 ++ (MailletCert317B6.B6 ++ (MailletCert317B7.B7 ++ (MailletCert317B8.B8 ++ (MailletCert317B9.B9)))))) MailletCert317B3.blk
    (CertSplit2.cert_suffix 158 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 95976056724214439433487596497262217170356368702525096429887221190457549320626 158))))) MailletCert317D.A MailletCert317B4.B4 (MailletCert317B5.B5 ++ (MailletCert317B6.B6 ++ (MailletCert317B7.B7 ++ (MailletCert317B8.B8 ++ (MailletCert317B9.B9))))) MailletCert317B4.blk
    (CertSplit2.cert_suffix 158 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 95976056724214439433487596497262217170356368702525096429887221190457549320626 158)))))) MailletCert317D.A MailletCert317B5.B5 (MailletCert317B6.B6 ++ (MailletCert317B7.B7 ++ (MailletCert317B8.B8 ++ (MailletCert317B9.B9)))) MailletCert317B5.blk
    (CertSplit2.cert_suffix 158 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 95976056724214439433487596497262217170356368702525096429887221190457549320626 158))))))) MailletCert317D.A MailletCert317B6.B6 (MailletCert317B7.B7 ++ (MailletCert317B8.B8 ++ (MailletCert317B9.B9))) MailletCert317B6.blk
    (CertSplit2.cert_suffix 158 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 95976056724214439433487596497262217170356368702525096429887221190457549320626 158)))))))) MailletCert317D.A MailletCert317B7.B7 (MailletCert317B8.B8 ++ (MailletCert317B9.B9)) MailletCert317B7.blk
    (CertSplit2.cert_suffix 158 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 95976056724214439433487596497262217170356368702525096429887221190457549320626 158))))))))) MailletCert317D.A MailletCert317B8.B8 (MailletCert317B9.B9) MailletCert317B8.blk
    (CertSplit2.cert_last 158 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 95976056724214439433487596497262217170356368702525096429887221190457549320626 158)))))))))) MailletCert317D.A MailletCert317B9.B9 MailletCert317B9.blk rfl)))))))))

theorem d_ne : (95976056724214439433487596497262217170356368702525096429887221190457549320626 : Int) ≠ 0 := by
  intro h
  have h' : false = true := congrArg (fun z : Int => Nat.beq z.natAbs 0) h
  exact Bool.noConfusion h'

/-- Every g of length 158 with A g = 0 is zero. -/
theorem kernel (g : List Int) (hg : g.length = 158) (h0 : mv A g = zeros 158) : g = zeros 158 :=
  kernel_zero 158 95976056724214439433487596497262217170356368702525096429887221190457549320626 d_ne A B len cert g hg h0

set_option maxRecDepth 100000 in
theorem delta : deltaOK 316 158 = true := rfl

/-- **Balanced ⇒ pairs for p = 317.** A list with entries in (0, 317) that is balanced for 1 ≤ t ≤ 158
    has as many copies of x as of 317 − x for every 1 ≤ x ≤ 158 (any length). -/
theorem pairs (c : List Nat) (hr : ∀ y, y ∈ c → 0 < y ∧ y < 317)
    (hb : ∀ t, 1 ≤ t → t < 1 + 158 → tsum 317 t c + tsum 317 t c = c.length * 317) :
    (rng 1 158).all (fun x => Nat.beq (cnt x c) (cnt (317 - x) c)) = true :=
  pairs_of_bal 316 158 95976056724214439433487596497262217170356368702525096429887221190457549320626 d_ne A B len cert A_def delta c hr hb

end MailletCert317

#print axioms MailletCert317.A_def
#print axioms MailletCert317.len
#print axioms MailletCert317.cert
#print axioms MailletCert317.d_ne
#print axioms MailletCert317.kernel
#print axioms MailletCert317.delta
#print axioms MailletCert317.pairs
