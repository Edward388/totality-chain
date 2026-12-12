/-
  hodge/MailletCert367.lean — T41 (goals G849b, G849c, G849g): for p = 367 the 183 × 183 matrix A[t][x] = 2⟨t x⟩ − p
  (1 ≤ t, x ≤ 183) is invertible over ℚ: an integer matrix B (assembled from 12 row blocks, hodge/CertSplit2) with
  B · A = d · I, d = 19490071288821372240756470721917747500634939999060565634873461356070659896539735431599389350166 (tools/maillet_cert_blk.py). With the finite check deltaOK and hodge/MailletBridge: every
  balanced list with entries in (0, 367) is a union of complementary pairs, at every length. Lean 4 core, rfl.
-/
import hodge.MailletCert367B0
import hodge.MailletCert367B1
import hodge.MailletCert367B2
import hodge.MailletCert367B3
import hodge.MailletCert367B4
import hodge.MailletCert367B5
import hodge.MailletCert367B6
import hodge.MailletCert367B7
import hodge.MailletCert367B8
import hodge.MailletCert367B9
import hodge.MailletCert367B10
import hodge.MailletCert367B11

set_option maxHeartbeats 0

namespace MailletCert367
open MailletLin MailletBridge

def A : List (List Int) := MailletCert367D.A
def B : List (List Int) := MailletCert367B0.B0 ++ (MailletCert367B1.B1 ++ (MailletCert367B2.B2 ++ (MailletCert367B3.B3 ++ (MailletCert367B4.B4 ++ (MailletCert367B5.B5 ++ (MailletCert367B6.B6 ++ (MailletCert367B7.B7 ++ (MailletCert367B8.B8 ++ (MailletCert367B9.B9 ++ (MailletCert367B10.B10 ++ (MailletCert367B11.B11)))))))))))

theorem A_def : A = (rng 1 183).map (fun t => rowA (366 + 1) t (rng 1 183)) := rfl
set_option maxRecDepth 100000 in
theorem len : allLen 183 A = true := rfl
set_option maxRecDepth 100000 in
theorem cert : lcs 183 B A = sid 19490071288821372240756470721917747500634939999060565634873461356070659896539735431599389350166 183 :=
  CertSplit2.cert_suffix 183 16 (sid 19490071288821372240756470721917747500634939999060565634873461356070659896539735431599389350166 183) MailletCert367D.A MailletCert367B0.B0 (MailletCert367B1.B1 ++ (MailletCert367B2.B2 ++ (MailletCert367B3.B3 ++ (MailletCert367B4.B4 ++ (MailletCert367B5.B5 ++ (MailletCert367B6.B6 ++ (MailletCert367B7.B7 ++ (MailletCert367B8.B8 ++ (MailletCert367B9.B9 ++ (MailletCert367B10.B10 ++ (MailletCert367B11.B11))))))))))) MailletCert367B0.blk
    (CertSplit2.cert_suffix 183 16 (List.drop 16 (sid 19490071288821372240756470721917747500634939999060565634873461356070659896539735431599389350166 183)) MailletCert367D.A MailletCert367B1.B1 (MailletCert367B2.B2 ++ (MailletCert367B3.B3 ++ (MailletCert367B4.B4 ++ (MailletCert367B5.B5 ++ (MailletCert367B6.B6 ++ (MailletCert367B7.B7 ++ (MailletCert367B8.B8 ++ (MailletCert367B9.B9 ++ (MailletCert367B10.B10 ++ (MailletCert367B11.B11)))))))))) MailletCert367B1.blk
    (CertSplit2.cert_suffix 183 16 (List.drop 16 (List.drop 16 (sid 19490071288821372240756470721917747500634939999060565634873461356070659896539735431599389350166 183))) MailletCert367D.A MailletCert367B2.B2 (MailletCert367B3.B3 ++ (MailletCert367B4.B4 ++ (MailletCert367B5.B5 ++ (MailletCert367B6.B6 ++ (MailletCert367B7.B7 ++ (MailletCert367B8.B8 ++ (MailletCert367B9.B9 ++ (MailletCert367B10.B10 ++ (MailletCert367B11.B11))))))))) MailletCert367B2.blk
    (CertSplit2.cert_suffix 183 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 19490071288821372240756470721917747500634939999060565634873461356070659896539735431599389350166 183)))) MailletCert367D.A MailletCert367B3.B3 (MailletCert367B4.B4 ++ (MailletCert367B5.B5 ++ (MailletCert367B6.B6 ++ (MailletCert367B7.B7 ++ (MailletCert367B8.B8 ++ (MailletCert367B9.B9 ++ (MailletCert367B10.B10 ++ (MailletCert367B11.B11)))))))) MailletCert367B3.blk
    (CertSplit2.cert_suffix 183 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 19490071288821372240756470721917747500634939999060565634873461356070659896539735431599389350166 183))))) MailletCert367D.A MailletCert367B4.B4 (MailletCert367B5.B5 ++ (MailletCert367B6.B6 ++ (MailletCert367B7.B7 ++ (MailletCert367B8.B8 ++ (MailletCert367B9.B9 ++ (MailletCert367B10.B10 ++ (MailletCert367B11.B11))))))) MailletCert367B4.blk
    (CertSplit2.cert_suffix 183 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 19490071288821372240756470721917747500634939999060565634873461356070659896539735431599389350166 183)))))) MailletCert367D.A MailletCert367B5.B5 (MailletCert367B6.B6 ++ (MailletCert367B7.B7 ++ (MailletCert367B8.B8 ++ (MailletCert367B9.B9 ++ (MailletCert367B10.B10 ++ (MailletCert367B11.B11)))))) MailletCert367B5.blk
    (CertSplit2.cert_suffix 183 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 19490071288821372240756470721917747500634939999060565634873461356070659896539735431599389350166 183))))))) MailletCert367D.A MailletCert367B6.B6 (MailletCert367B7.B7 ++ (MailletCert367B8.B8 ++ (MailletCert367B9.B9 ++ (MailletCert367B10.B10 ++ (MailletCert367B11.B11))))) MailletCert367B6.blk
    (CertSplit2.cert_suffix 183 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 19490071288821372240756470721917747500634939999060565634873461356070659896539735431599389350166 183)))))))) MailletCert367D.A MailletCert367B7.B7 (MailletCert367B8.B8 ++ (MailletCert367B9.B9 ++ (MailletCert367B10.B10 ++ (MailletCert367B11.B11)))) MailletCert367B7.blk
    (CertSplit2.cert_suffix 183 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 19490071288821372240756470721917747500634939999060565634873461356070659896539735431599389350166 183))))))))) MailletCert367D.A MailletCert367B8.B8 (MailletCert367B9.B9 ++ (MailletCert367B10.B10 ++ (MailletCert367B11.B11))) MailletCert367B8.blk
    (CertSplit2.cert_suffix 183 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 19490071288821372240756470721917747500634939999060565634873461356070659896539735431599389350166 183)))))))))) MailletCert367D.A MailletCert367B9.B9 (MailletCert367B10.B10 ++ (MailletCert367B11.B11)) MailletCert367B9.blk
    (CertSplit2.cert_suffix 183 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 19490071288821372240756470721917747500634939999060565634873461356070659896539735431599389350166 183))))))))))) MailletCert367D.A MailletCert367B10.B10 (MailletCert367B11.B11) MailletCert367B10.blk
    (CertSplit2.cert_last 183 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 19490071288821372240756470721917747500634939999060565634873461356070659896539735431599389350166 183)))))))))))) MailletCert367D.A MailletCert367B11.B11 MailletCert367B11.blk rfl)))))))))))

theorem d_ne : (19490071288821372240756470721917747500634939999060565634873461356070659896539735431599389350166 : Int) ≠ 0 := by
  intro h
  have h' : false = true := congrArg (fun z : Int => Nat.beq z.natAbs 0) h
  exact Bool.noConfusion h'

/-- Every g of length 183 with A g = 0 is zero. -/
theorem kernel (g : List Int) (hg : g.length = 183) (h0 : mv A g = zeros 183) : g = zeros 183 :=
  kernel_zero 183 19490071288821372240756470721917747500634939999060565634873461356070659896539735431599389350166 d_ne A B len cert g hg h0

set_option maxRecDepth 100000 in
theorem delta : deltaOK 366 183 = true := rfl

/-- **Balanced ⇒ pairs for p = 367.** A list with entries in (0, 367) that is balanced for 1 ≤ t ≤ 183
    has as many copies of x as of 367 − x for every 1 ≤ x ≤ 183 (any length). -/
theorem pairs (c : List Nat) (hr : ∀ y, y ∈ c → 0 < y ∧ y < 367)
    (hb : ∀ t, 1 ≤ t → t < 1 + 183 → tsum 367 t c + tsum 367 t c = c.length * 367) :
    (rng 1 183).all (fun x => Nat.beq (cnt x c) (cnt (367 - x) c)) = true :=
  pairs_of_bal 366 183 19490071288821372240756470721917747500634939999060565634873461356070659896539735431599389350166 d_ne A B len cert A_def delta c hr hb

end MailletCert367

#print axioms MailletCert367.A_def
#print axioms MailletCert367.len
#print axioms MailletCert367.cert
#print axioms MailletCert367.d_ne
#print axioms MailletCert367.kernel
#print axioms MailletCert367.delta
#print axioms MailletCert367.pairs
