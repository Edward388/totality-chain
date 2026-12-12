/-
  hodge/MailletCert331.lean — T41 (goals G849b, G849c, G849g): for p = 331 the 165 × 165 matrix A[t][x] = 2⟨t x⟩ − p
  (1 ≤ t, x ≤ 165) is invertible over ℚ: an integer matrix B (assembled from 11 row blocks, hodge/CertSplit2) with
  B · A = d · I, d = 278065397927362211742990098518942684204006014322943215487518144564327628547198 (tools/maillet_cert_blk.py). With the finite check deltaOK and hodge/MailletBridge: every
  balanced list with entries in (0, 331) is a union of complementary pairs, at every length. Lean 4 core, rfl.
-/
import hodge.MailletCert331B0
import hodge.MailletCert331B1
import hodge.MailletCert331B2
import hodge.MailletCert331B3
import hodge.MailletCert331B4
import hodge.MailletCert331B5
import hodge.MailletCert331B6
import hodge.MailletCert331B7
import hodge.MailletCert331B8
import hodge.MailletCert331B9
import hodge.MailletCert331B10

set_option maxHeartbeats 0

namespace MailletCert331
open MailletLin MailletBridge

def A : List (List Int) := MailletCert331D.A
def B : List (List Int) := MailletCert331B0.B0 ++ (MailletCert331B1.B1 ++ (MailletCert331B2.B2 ++ (MailletCert331B3.B3 ++ (MailletCert331B4.B4 ++ (MailletCert331B5.B5 ++ (MailletCert331B6.B6 ++ (MailletCert331B7.B7 ++ (MailletCert331B8.B8 ++ (MailletCert331B9.B9 ++ (MailletCert331B10.B10))))))))))

theorem A_def : A = (rng 1 165).map (fun t => rowA (330 + 1) t (rng 1 165)) := rfl
set_option maxRecDepth 100000 in
theorem len : allLen 165 A = true := rfl
set_option maxRecDepth 100000 in
theorem cert : lcs 165 B A = sid 278065397927362211742990098518942684204006014322943215487518144564327628547198 165 :=
  CertSplit2.cert_suffix 165 16 (sid 278065397927362211742990098518942684204006014322943215487518144564327628547198 165) MailletCert331D.A MailletCert331B0.B0 (MailletCert331B1.B1 ++ (MailletCert331B2.B2 ++ (MailletCert331B3.B3 ++ (MailletCert331B4.B4 ++ (MailletCert331B5.B5 ++ (MailletCert331B6.B6 ++ (MailletCert331B7.B7 ++ (MailletCert331B8.B8 ++ (MailletCert331B9.B9 ++ (MailletCert331B10.B10)))))))))) MailletCert331B0.blk
    (CertSplit2.cert_suffix 165 16 (List.drop 16 (sid 278065397927362211742990098518942684204006014322943215487518144564327628547198 165)) MailletCert331D.A MailletCert331B1.B1 (MailletCert331B2.B2 ++ (MailletCert331B3.B3 ++ (MailletCert331B4.B4 ++ (MailletCert331B5.B5 ++ (MailletCert331B6.B6 ++ (MailletCert331B7.B7 ++ (MailletCert331B8.B8 ++ (MailletCert331B9.B9 ++ (MailletCert331B10.B10))))))))) MailletCert331B1.blk
    (CertSplit2.cert_suffix 165 16 (List.drop 16 (List.drop 16 (sid 278065397927362211742990098518942684204006014322943215487518144564327628547198 165))) MailletCert331D.A MailletCert331B2.B2 (MailletCert331B3.B3 ++ (MailletCert331B4.B4 ++ (MailletCert331B5.B5 ++ (MailletCert331B6.B6 ++ (MailletCert331B7.B7 ++ (MailletCert331B8.B8 ++ (MailletCert331B9.B9 ++ (MailletCert331B10.B10)))))))) MailletCert331B2.blk
    (CertSplit2.cert_suffix 165 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 278065397927362211742990098518942684204006014322943215487518144564327628547198 165)))) MailletCert331D.A MailletCert331B3.B3 (MailletCert331B4.B4 ++ (MailletCert331B5.B5 ++ (MailletCert331B6.B6 ++ (MailletCert331B7.B7 ++ (MailletCert331B8.B8 ++ (MailletCert331B9.B9 ++ (MailletCert331B10.B10))))))) MailletCert331B3.blk
    (CertSplit2.cert_suffix 165 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 278065397927362211742990098518942684204006014322943215487518144564327628547198 165))))) MailletCert331D.A MailletCert331B4.B4 (MailletCert331B5.B5 ++ (MailletCert331B6.B6 ++ (MailletCert331B7.B7 ++ (MailletCert331B8.B8 ++ (MailletCert331B9.B9 ++ (MailletCert331B10.B10)))))) MailletCert331B4.blk
    (CertSplit2.cert_suffix 165 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 278065397927362211742990098518942684204006014322943215487518144564327628547198 165)))))) MailletCert331D.A MailletCert331B5.B5 (MailletCert331B6.B6 ++ (MailletCert331B7.B7 ++ (MailletCert331B8.B8 ++ (MailletCert331B9.B9 ++ (MailletCert331B10.B10))))) MailletCert331B5.blk
    (CertSplit2.cert_suffix 165 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 278065397927362211742990098518942684204006014322943215487518144564327628547198 165))))))) MailletCert331D.A MailletCert331B6.B6 (MailletCert331B7.B7 ++ (MailletCert331B8.B8 ++ (MailletCert331B9.B9 ++ (MailletCert331B10.B10)))) MailletCert331B6.blk
    (CertSplit2.cert_suffix 165 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 278065397927362211742990098518942684204006014322943215487518144564327628547198 165)))))))) MailletCert331D.A MailletCert331B7.B7 (MailletCert331B8.B8 ++ (MailletCert331B9.B9 ++ (MailletCert331B10.B10))) MailletCert331B7.blk
    (CertSplit2.cert_suffix 165 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 278065397927362211742990098518942684204006014322943215487518144564327628547198 165))))))))) MailletCert331D.A MailletCert331B8.B8 (MailletCert331B9.B9 ++ (MailletCert331B10.B10)) MailletCert331B8.blk
    (CertSplit2.cert_suffix 165 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 278065397927362211742990098518942684204006014322943215487518144564327628547198 165)))))))))) MailletCert331D.A MailletCert331B9.B9 (MailletCert331B10.B10) MailletCert331B9.blk
    (CertSplit2.cert_last 165 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 278065397927362211742990098518942684204006014322943215487518144564327628547198 165))))))))))) MailletCert331D.A MailletCert331B10.B10 MailletCert331B10.blk rfl))))))))))

theorem d_ne : (278065397927362211742990098518942684204006014322943215487518144564327628547198 : Int) ≠ 0 := by
  intro h
  have h' : false = true := congrArg (fun z : Int => Nat.beq z.natAbs 0) h
  exact Bool.noConfusion h'

/-- Every g of length 165 with A g = 0 is zero. -/
theorem kernel (g : List Int) (hg : g.length = 165) (h0 : mv A g = zeros 165) : g = zeros 165 :=
  kernel_zero 165 278065397927362211742990098518942684204006014322943215487518144564327628547198 d_ne A B len cert g hg h0

set_option maxRecDepth 100000 in
theorem delta : deltaOK 330 165 = true := rfl

/-- **Balanced ⇒ pairs for p = 331.** A list with entries in (0, 331) that is balanced for 1 ≤ t ≤ 165
    has as many copies of x as of 331 − x for every 1 ≤ x ≤ 165 (any length). -/
theorem pairs (c : List Nat) (hr : ∀ y, y ∈ c → 0 < y ∧ y < 331)
    (hb : ∀ t, 1 ≤ t → t < 1 + 165 → tsum 331 t c + tsum 331 t c = c.length * 331) :
    (rng 1 165).all (fun x => Nat.beq (cnt x c) (cnt (331 - x) c)) = true :=
  pairs_of_bal 330 165 278065397927362211742990098518942684204006014322943215487518144564327628547198 d_ne A B len cert A_def delta c hr hb

end MailletCert331

#print axioms MailletCert331.A_def
#print axioms MailletCert331.len
#print axioms MailletCert331.cert
#print axioms MailletCert331.d_ne
#print axioms MailletCert331.kernel
#print axioms MailletCert331.delta
#print axioms MailletCert331.pairs
