/-
  hodge/MailletCert353.lean — T41 (goals G849b, G849c, G849g): for p = 353 the 176 × 176 matrix A[t][x] = 2⟨t x⟩ − p
  (1 ≤ t, x ≤ 176) is invertible over ℚ: an integer matrix B (assembled from 11 row blocks, hodge/CertSplit2) with
  B · A = d · I, d = 663441822222865218233157081283089676712676476855703343273551202043180239300023591926914 (tools/maillet_cert_blk.py). With the finite check deltaOK and hodge/MailletBridge: every
  balanced list with entries in (0, 353) is a union of complementary pairs, at every length. Lean 4 core, rfl.
-/
import hodge.MailletCert353B0
import hodge.MailletCert353B1
import hodge.MailletCert353B2
import hodge.MailletCert353B3
import hodge.MailletCert353B4
import hodge.MailletCert353B5
import hodge.MailletCert353B6
import hodge.MailletCert353B7
import hodge.MailletCert353B8
import hodge.MailletCert353B9
import hodge.MailletCert353B10

set_option maxHeartbeats 0

namespace MailletCert353
open MailletLin MailletBridge

def A : List (List Int) := MailletCert353D.A
def B : List (List Int) := MailletCert353B0.B0 ++ (MailletCert353B1.B1 ++ (MailletCert353B2.B2 ++ (MailletCert353B3.B3 ++ (MailletCert353B4.B4 ++ (MailletCert353B5.B5 ++ (MailletCert353B6.B6 ++ (MailletCert353B7.B7 ++ (MailletCert353B8.B8 ++ (MailletCert353B9.B9 ++ (MailletCert353B10.B10))))))))))

theorem A_def : A = (rng 1 176).map (fun t => rowA (352 + 1) t (rng 1 176)) := rfl
set_option maxRecDepth 100000 in
theorem len : allLen 176 A = true := rfl
set_option maxRecDepth 100000 in
theorem cert : lcs 176 B A = sid 663441822222865218233157081283089676712676476855703343273551202043180239300023591926914 176 :=
  CertSplit2.cert_suffix 176 16 (sid 663441822222865218233157081283089676712676476855703343273551202043180239300023591926914 176) MailletCert353D.A MailletCert353B0.B0 (MailletCert353B1.B1 ++ (MailletCert353B2.B2 ++ (MailletCert353B3.B3 ++ (MailletCert353B4.B4 ++ (MailletCert353B5.B5 ++ (MailletCert353B6.B6 ++ (MailletCert353B7.B7 ++ (MailletCert353B8.B8 ++ (MailletCert353B9.B9 ++ (MailletCert353B10.B10)))))))))) MailletCert353B0.blk
    (CertSplit2.cert_suffix 176 16 (List.drop 16 (sid 663441822222865218233157081283089676712676476855703343273551202043180239300023591926914 176)) MailletCert353D.A MailletCert353B1.B1 (MailletCert353B2.B2 ++ (MailletCert353B3.B3 ++ (MailletCert353B4.B4 ++ (MailletCert353B5.B5 ++ (MailletCert353B6.B6 ++ (MailletCert353B7.B7 ++ (MailletCert353B8.B8 ++ (MailletCert353B9.B9 ++ (MailletCert353B10.B10))))))))) MailletCert353B1.blk
    (CertSplit2.cert_suffix 176 16 (List.drop 16 (List.drop 16 (sid 663441822222865218233157081283089676712676476855703343273551202043180239300023591926914 176))) MailletCert353D.A MailletCert353B2.B2 (MailletCert353B3.B3 ++ (MailletCert353B4.B4 ++ (MailletCert353B5.B5 ++ (MailletCert353B6.B6 ++ (MailletCert353B7.B7 ++ (MailletCert353B8.B8 ++ (MailletCert353B9.B9 ++ (MailletCert353B10.B10)))))))) MailletCert353B2.blk
    (CertSplit2.cert_suffix 176 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 663441822222865218233157081283089676712676476855703343273551202043180239300023591926914 176)))) MailletCert353D.A MailletCert353B3.B3 (MailletCert353B4.B4 ++ (MailletCert353B5.B5 ++ (MailletCert353B6.B6 ++ (MailletCert353B7.B7 ++ (MailletCert353B8.B8 ++ (MailletCert353B9.B9 ++ (MailletCert353B10.B10))))))) MailletCert353B3.blk
    (CertSplit2.cert_suffix 176 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 663441822222865218233157081283089676712676476855703343273551202043180239300023591926914 176))))) MailletCert353D.A MailletCert353B4.B4 (MailletCert353B5.B5 ++ (MailletCert353B6.B6 ++ (MailletCert353B7.B7 ++ (MailletCert353B8.B8 ++ (MailletCert353B9.B9 ++ (MailletCert353B10.B10)))))) MailletCert353B4.blk
    (CertSplit2.cert_suffix 176 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 663441822222865218233157081283089676712676476855703343273551202043180239300023591926914 176)))))) MailletCert353D.A MailletCert353B5.B5 (MailletCert353B6.B6 ++ (MailletCert353B7.B7 ++ (MailletCert353B8.B8 ++ (MailletCert353B9.B9 ++ (MailletCert353B10.B10))))) MailletCert353B5.blk
    (CertSplit2.cert_suffix 176 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 663441822222865218233157081283089676712676476855703343273551202043180239300023591926914 176))))))) MailletCert353D.A MailletCert353B6.B6 (MailletCert353B7.B7 ++ (MailletCert353B8.B8 ++ (MailletCert353B9.B9 ++ (MailletCert353B10.B10)))) MailletCert353B6.blk
    (CertSplit2.cert_suffix 176 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 663441822222865218233157081283089676712676476855703343273551202043180239300023591926914 176)))))))) MailletCert353D.A MailletCert353B7.B7 (MailletCert353B8.B8 ++ (MailletCert353B9.B9 ++ (MailletCert353B10.B10))) MailletCert353B7.blk
    (CertSplit2.cert_suffix 176 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 663441822222865218233157081283089676712676476855703343273551202043180239300023591926914 176))))))))) MailletCert353D.A MailletCert353B8.B8 (MailletCert353B9.B9 ++ (MailletCert353B10.B10)) MailletCert353B8.blk
    (CertSplit2.cert_suffix 176 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 663441822222865218233157081283089676712676476855703343273551202043180239300023591926914 176)))))))))) MailletCert353D.A MailletCert353B9.B9 (MailletCert353B10.B10) MailletCert353B9.blk
    (CertSplit2.cert_last 176 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 663441822222865218233157081283089676712676476855703343273551202043180239300023591926914 176))))))))))) MailletCert353D.A MailletCert353B10.B10 MailletCert353B10.blk rfl))))))))))

theorem d_ne : (663441822222865218233157081283089676712676476855703343273551202043180239300023591926914 : Int) ≠ 0 := by
  intro h
  have h' : false = true := congrArg (fun z : Int => Nat.beq z.natAbs 0) h
  exact Bool.noConfusion h'

/-- Every g of length 176 with A g = 0 is zero. -/
theorem kernel (g : List Int) (hg : g.length = 176) (h0 : mv A g = zeros 176) : g = zeros 176 :=
  kernel_zero 176 663441822222865218233157081283089676712676476855703343273551202043180239300023591926914 d_ne A B len cert g hg h0

set_option maxRecDepth 100000 in
theorem delta : deltaOK 352 176 = true := rfl

/-- **Balanced ⇒ pairs for p = 353.** A list with entries in (0, 353) that is balanced for 1 ≤ t ≤ 176
    has as many copies of x as of 353 − x for every 1 ≤ x ≤ 176 (any length). -/
theorem pairs (c : List Nat) (hr : ∀ y, y ∈ c → 0 < y ∧ y < 353)
    (hb : ∀ t, 1 ≤ t → t < 1 + 176 → tsum 353 t c + tsum 353 t c = c.length * 353) :
    (rng 1 176).all (fun x => Nat.beq (cnt x c) (cnt (353 - x) c)) = true :=
  pairs_of_bal 352 176 663441822222865218233157081283089676712676476855703343273551202043180239300023591926914 d_ne A B len cert A_def delta c hr hb

end MailletCert353

#print axioms MailletCert353.A_def
#print axioms MailletCert353.len
#print axioms MailletCert353.cert
#print axioms MailletCert353.d_ne
#print axioms MailletCert353.kernel
#print axioms MailletCert353.delta
#print axioms MailletCert353.pairs
