/-
  hodge/MailletCert419.lean — T41 (goals G849b, G849c, G849g): for p = 419 the 209 × 209 matrix A[t][x] = 2⟨t x⟩ − p
  (1 ≤ t, x ≤ 209) is invertible over ℚ: an integer matrix B (assembled from 14 row blocks, hodge/CertSplit2) with
  B · A = d · I, d = 132958065801666401820242436413976634391572929444028077476776975292971788140029048751346499371035771909877381252138 (tools/maillet_cert_blk.py). With the finite check deltaOK and hodge/MailletBridge: every
  balanced list with entries in (0, 419) is a union of complementary pairs, at every length. Lean 4 core, rfl.
-/
import hodge.MailletCert419B0
import hodge.MailletCert419B1
import hodge.MailletCert419B2
import hodge.MailletCert419B3
import hodge.MailletCert419B4
import hodge.MailletCert419B5
import hodge.MailletCert419B6
import hodge.MailletCert419B7
import hodge.MailletCert419B8
import hodge.MailletCert419B9
import hodge.MailletCert419B10
import hodge.MailletCert419B11
import hodge.MailletCert419B12
import hodge.MailletCert419B13

set_option maxHeartbeats 0

namespace MailletCert419
open MailletLin MailletBridge

def A : List (List Int) := MailletCert419D.A
def B : List (List Int) := MailletCert419B0.B0 ++ (MailletCert419B1.B1 ++ (MailletCert419B2.B2 ++ (MailletCert419B3.B3 ++ (MailletCert419B4.B4 ++ (MailletCert419B5.B5 ++ (MailletCert419B6.B6 ++ (MailletCert419B7.B7 ++ (MailletCert419B8.B8 ++ (MailletCert419B9.B9 ++ (MailletCert419B10.B10 ++ (MailletCert419B11.B11 ++ (MailletCert419B12.B12 ++ (MailletCert419B13.B13)))))))))))))

theorem A_def : A = (rng 1 209).map (fun t => rowA (418 + 1) t (rng 1 209)) := rfl
set_option maxRecDepth 100000 in
theorem len : allLen 209 A = true := rfl
set_option maxRecDepth 100000 in
theorem cert : lcs 209 B A = sid 132958065801666401820242436413976634391572929444028077476776975292971788140029048751346499371035771909877381252138 209 :=
  CertSplit2.cert_suffix 209 16 (sid 132958065801666401820242436413976634391572929444028077476776975292971788140029048751346499371035771909877381252138 209) MailletCert419D.A MailletCert419B0.B0 (MailletCert419B1.B1 ++ (MailletCert419B2.B2 ++ (MailletCert419B3.B3 ++ (MailletCert419B4.B4 ++ (MailletCert419B5.B5 ++ (MailletCert419B6.B6 ++ (MailletCert419B7.B7 ++ (MailletCert419B8.B8 ++ (MailletCert419B9.B9 ++ (MailletCert419B10.B10 ++ (MailletCert419B11.B11 ++ (MailletCert419B12.B12 ++ (MailletCert419B13.B13))))))))))))) MailletCert419B0.blk
    (CertSplit2.cert_suffix 209 16 (List.drop 16 (sid 132958065801666401820242436413976634391572929444028077476776975292971788140029048751346499371035771909877381252138 209)) MailletCert419D.A MailletCert419B1.B1 (MailletCert419B2.B2 ++ (MailletCert419B3.B3 ++ (MailletCert419B4.B4 ++ (MailletCert419B5.B5 ++ (MailletCert419B6.B6 ++ (MailletCert419B7.B7 ++ (MailletCert419B8.B8 ++ (MailletCert419B9.B9 ++ (MailletCert419B10.B10 ++ (MailletCert419B11.B11 ++ (MailletCert419B12.B12 ++ (MailletCert419B13.B13)))))))))))) MailletCert419B1.blk
    (CertSplit2.cert_suffix 209 16 (List.drop 16 (List.drop 16 (sid 132958065801666401820242436413976634391572929444028077476776975292971788140029048751346499371035771909877381252138 209))) MailletCert419D.A MailletCert419B2.B2 (MailletCert419B3.B3 ++ (MailletCert419B4.B4 ++ (MailletCert419B5.B5 ++ (MailletCert419B6.B6 ++ (MailletCert419B7.B7 ++ (MailletCert419B8.B8 ++ (MailletCert419B9.B9 ++ (MailletCert419B10.B10 ++ (MailletCert419B11.B11 ++ (MailletCert419B12.B12 ++ (MailletCert419B13.B13))))))))))) MailletCert419B2.blk
    (CertSplit2.cert_suffix 209 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 132958065801666401820242436413976634391572929444028077476776975292971788140029048751346499371035771909877381252138 209)))) MailletCert419D.A MailletCert419B3.B3 (MailletCert419B4.B4 ++ (MailletCert419B5.B5 ++ (MailletCert419B6.B6 ++ (MailletCert419B7.B7 ++ (MailletCert419B8.B8 ++ (MailletCert419B9.B9 ++ (MailletCert419B10.B10 ++ (MailletCert419B11.B11 ++ (MailletCert419B12.B12 ++ (MailletCert419B13.B13)))))))))) MailletCert419B3.blk
    (CertSplit2.cert_suffix 209 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 132958065801666401820242436413976634391572929444028077476776975292971788140029048751346499371035771909877381252138 209))))) MailletCert419D.A MailletCert419B4.B4 (MailletCert419B5.B5 ++ (MailletCert419B6.B6 ++ (MailletCert419B7.B7 ++ (MailletCert419B8.B8 ++ (MailletCert419B9.B9 ++ (MailletCert419B10.B10 ++ (MailletCert419B11.B11 ++ (MailletCert419B12.B12 ++ (MailletCert419B13.B13))))))))) MailletCert419B4.blk
    (CertSplit2.cert_suffix 209 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 132958065801666401820242436413976634391572929444028077476776975292971788140029048751346499371035771909877381252138 209)))))) MailletCert419D.A MailletCert419B5.B5 (MailletCert419B6.B6 ++ (MailletCert419B7.B7 ++ (MailletCert419B8.B8 ++ (MailletCert419B9.B9 ++ (MailletCert419B10.B10 ++ (MailletCert419B11.B11 ++ (MailletCert419B12.B12 ++ (MailletCert419B13.B13)))))))) MailletCert419B5.blk
    (CertSplit2.cert_suffix 209 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 132958065801666401820242436413976634391572929444028077476776975292971788140029048751346499371035771909877381252138 209))))))) MailletCert419D.A MailletCert419B6.B6 (MailletCert419B7.B7 ++ (MailletCert419B8.B8 ++ (MailletCert419B9.B9 ++ (MailletCert419B10.B10 ++ (MailletCert419B11.B11 ++ (MailletCert419B12.B12 ++ (MailletCert419B13.B13))))))) MailletCert419B6.blk
    (CertSplit2.cert_suffix 209 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 132958065801666401820242436413976634391572929444028077476776975292971788140029048751346499371035771909877381252138 209)))))))) MailletCert419D.A MailletCert419B7.B7 (MailletCert419B8.B8 ++ (MailletCert419B9.B9 ++ (MailletCert419B10.B10 ++ (MailletCert419B11.B11 ++ (MailletCert419B12.B12 ++ (MailletCert419B13.B13)))))) MailletCert419B7.blk
    (CertSplit2.cert_suffix 209 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 132958065801666401820242436413976634391572929444028077476776975292971788140029048751346499371035771909877381252138 209))))))))) MailletCert419D.A MailletCert419B8.B8 (MailletCert419B9.B9 ++ (MailletCert419B10.B10 ++ (MailletCert419B11.B11 ++ (MailletCert419B12.B12 ++ (MailletCert419B13.B13))))) MailletCert419B8.blk
    (CertSplit2.cert_suffix 209 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 132958065801666401820242436413976634391572929444028077476776975292971788140029048751346499371035771909877381252138 209)))))))))) MailletCert419D.A MailletCert419B9.B9 (MailletCert419B10.B10 ++ (MailletCert419B11.B11 ++ (MailletCert419B12.B12 ++ (MailletCert419B13.B13)))) MailletCert419B9.blk
    (CertSplit2.cert_suffix 209 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 132958065801666401820242436413976634391572929444028077476776975292971788140029048751346499371035771909877381252138 209))))))))))) MailletCert419D.A MailletCert419B10.B10 (MailletCert419B11.B11 ++ (MailletCert419B12.B12 ++ (MailletCert419B13.B13))) MailletCert419B10.blk
    (CertSplit2.cert_suffix 209 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 132958065801666401820242436413976634391572929444028077476776975292971788140029048751346499371035771909877381252138 209)))))))))))) MailletCert419D.A MailletCert419B11.B11 (MailletCert419B12.B12 ++ (MailletCert419B13.B13)) MailletCert419B11.blk
    (CertSplit2.cert_suffix 209 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 132958065801666401820242436413976634391572929444028077476776975292971788140029048751346499371035771909877381252138 209))))))))))))) MailletCert419D.A MailletCert419B12.B12 (MailletCert419B13.B13) MailletCert419B12.blk
    (CertSplit2.cert_last 209 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 132958065801666401820242436413976634391572929444028077476776975292971788140029048751346499371035771909877381252138 209)))))))))))))) MailletCert419D.A MailletCert419B13.B13 MailletCert419B13.blk rfl)))))))))))))

theorem d_ne : (132958065801666401820242436413976634391572929444028077476776975292971788140029048751346499371035771909877381252138 : Int) ≠ 0 := by
  intro h
  have h' : false = true := congrArg (fun z : Int => Nat.beq z.natAbs 0) h
  exact Bool.noConfusion h'

/-- Every g of length 209 with A g = 0 is zero. -/
theorem kernel (g : List Int) (hg : g.length = 209) (h0 : mv A g = zeros 209) : g = zeros 209 :=
  kernel_zero 209 132958065801666401820242436413976634391572929444028077476776975292971788140029048751346499371035771909877381252138 d_ne A B len cert g hg h0

set_option maxRecDepth 100000 in
theorem delta : deltaOK 418 209 = true := rfl

/-- **Balanced ⇒ pairs for p = 419.** A list with entries in (0, 419) that is balanced for 1 ≤ t ≤ 209
    has as many copies of x as of 419 − x for every 1 ≤ x ≤ 209 (any length). -/
theorem pairs (c : List Nat) (hr : ∀ y, y ∈ c → 0 < y ∧ y < 419)
    (hb : ∀ t, 1 ≤ t → t < 1 + 209 → tsum 419 t c + tsum 419 t c = c.length * 419) :
    (rng 1 209).all (fun x => Nat.beq (cnt x c) (cnt (419 - x) c)) = true :=
  pairs_of_bal 418 209 132958065801666401820242436413976634391572929444028077476776975292971788140029048751346499371035771909877381252138 d_ne A B len cert A_def delta c hr hb

end MailletCert419

#print axioms MailletCert419.A_def
#print axioms MailletCert419.len
#print axioms MailletCert419.cert
#print axioms MailletCert419.d_ne
#print axioms MailletCert419.kernel
#print axioms MailletCert419.delta
#print axioms MailletCert419.pairs
