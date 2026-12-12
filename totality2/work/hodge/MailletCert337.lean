/-
  hodge/MailletCert337.lean — T41 (goals G849b, G849c, G849g): for p = 337 the 168 × 168 matrix A[t][x] = 2⟨t x⟩ − p
  (1 ≤ t, x ≤ 168) is invertible over ℚ: an integer matrix B (assembled from 11 row blocks, hodge/CertSplit2) with
  B · A = d · I, d = 24733171839930748519871013111305663791323667431781439313461501934705985148391556 (tools/maillet_cert_blk.py). With the finite check deltaOK and hodge/MailletBridge: every
  balanced list with entries in (0, 337) is a union of complementary pairs, at every length. Lean 4 core, rfl.
-/
import hodge.MailletCert337B0
import hodge.MailletCert337B1
import hodge.MailletCert337B2
import hodge.MailletCert337B3
import hodge.MailletCert337B4
import hodge.MailletCert337B5
import hodge.MailletCert337B6
import hodge.MailletCert337B7
import hodge.MailletCert337B8
import hodge.MailletCert337B9
import hodge.MailletCert337B10

set_option maxHeartbeats 0

namespace MailletCert337
open MailletLin MailletBridge

def A : List (List Int) := MailletCert337D.A
def B : List (List Int) := MailletCert337B0.B0 ++ (MailletCert337B1.B1 ++ (MailletCert337B2.B2 ++ (MailletCert337B3.B3 ++ (MailletCert337B4.B4 ++ (MailletCert337B5.B5 ++ (MailletCert337B6.B6 ++ (MailletCert337B7.B7 ++ (MailletCert337B8.B8 ++ (MailletCert337B9.B9 ++ (MailletCert337B10.B10))))))))))

theorem A_def : A = (rng 1 168).map (fun t => rowA (336 + 1) t (rng 1 168)) := rfl
set_option maxRecDepth 100000 in
theorem len : allLen 168 A = true := rfl
set_option maxRecDepth 100000 in
theorem cert : lcs 168 B A = sid 24733171839930748519871013111305663791323667431781439313461501934705985148391556 168 :=
  CertSplit2.cert_suffix 168 16 (sid 24733171839930748519871013111305663791323667431781439313461501934705985148391556 168) MailletCert337D.A MailletCert337B0.B0 (MailletCert337B1.B1 ++ (MailletCert337B2.B2 ++ (MailletCert337B3.B3 ++ (MailletCert337B4.B4 ++ (MailletCert337B5.B5 ++ (MailletCert337B6.B6 ++ (MailletCert337B7.B7 ++ (MailletCert337B8.B8 ++ (MailletCert337B9.B9 ++ (MailletCert337B10.B10)))))))))) MailletCert337B0.blk
    (CertSplit2.cert_suffix 168 16 (List.drop 16 (sid 24733171839930748519871013111305663791323667431781439313461501934705985148391556 168)) MailletCert337D.A MailletCert337B1.B1 (MailletCert337B2.B2 ++ (MailletCert337B3.B3 ++ (MailletCert337B4.B4 ++ (MailletCert337B5.B5 ++ (MailletCert337B6.B6 ++ (MailletCert337B7.B7 ++ (MailletCert337B8.B8 ++ (MailletCert337B9.B9 ++ (MailletCert337B10.B10))))))))) MailletCert337B1.blk
    (CertSplit2.cert_suffix 168 16 (List.drop 16 (List.drop 16 (sid 24733171839930748519871013111305663791323667431781439313461501934705985148391556 168))) MailletCert337D.A MailletCert337B2.B2 (MailletCert337B3.B3 ++ (MailletCert337B4.B4 ++ (MailletCert337B5.B5 ++ (MailletCert337B6.B6 ++ (MailletCert337B7.B7 ++ (MailletCert337B8.B8 ++ (MailletCert337B9.B9 ++ (MailletCert337B10.B10)))))))) MailletCert337B2.blk
    (CertSplit2.cert_suffix 168 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 24733171839930748519871013111305663791323667431781439313461501934705985148391556 168)))) MailletCert337D.A MailletCert337B3.B3 (MailletCert337B4.B4 ++ (MailletCert337B5.B5 ++ (MailletCert337B6.B6 ++ (MailletCert337B7.B7 ++ (MailletCert337B8.B8 ++ (MailletCert337B9.B9 ++ (MailletCert337B10.B10))))))) MailletCert337B3.blk
    (CertSplit2.cert_suffix 168 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 24733171839930748519871013111305663791323667431781439313461501934705985148391556 168))))) MailletCert337D.A MailletCert337B4.B4 (MailletCert337B5.B5 ++ (MailletCert337B6.B6 ++ (MailletCert337B7.B7 ++ (MailletCert337B8.B8 ++ (MailletCert337B9.B9 ++ (MailletCert337B10.B10)))))) MailletCert337B4.blk
    (CertSplit2.cert_suffix 168 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 24733171839930748519871013111305663791323667431781439313461501934705985148391556 168)))))) MailletCert337D.A MailletCert337B5.B5 (MailletCert337B6.B6 ++ (MailletCert337B7.B7 ++ (MailletCert337B8.B8 ++ (MailletCert337B9.B9 ++ (MailletCert337B10.B10))))) MailletCert337B5.blk
    (CertSplit2.cert_suffix 168 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 24733171839930748519871013111305663791323667431781439313461501934705985148391556 168))))))) MailletCert337D.A MailletCert337B6.B6 (MailletCert337B7.B7 ++ (MailletCert337B8.B8 ++ (MailletCert337B9.B9 ++ (MailletCert337B10.B10)))) MailletCert337B6.blk
    (CertSplit2.cert_suffix 168 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 24733171839930748519871013111305663791323667431781439313461501934705985148391556 168)))))))) MailletCert337D.A MailletCert337B7.B7 (MailletCert337B8.B8 ++ (MailletCert337B9.B9 ++ (MailletCert337B10.B10))) MailletCert337B7.blk
    (CertSplit2.cert_suffix 168 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 24733171839930748519871013111305663791323667431781439313461501934705985148391556 168))))))))) MailletCert337D.A MailletCert337B8.B8 (MailletCert337B9.B9 ++ (MailletCert337B10.B10)) MailletCert337B8.blk
    (CertSplit2.cert_suffix 168 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 24733171839930748519871013111305663791323667431781439313461501934705985148391556 168)))))))))) MailletCert337D.A MailletCert337B9.B9 (MailletCert337B10.B10) MailletCert337B9.blk
    (CertSplit2.cert_last 168 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 24733171839930748519871013111305663791323667431781439313461501934705985148391556 168))))))))))) MailletCert337D.A MailletCert337B10.B10 MailletCert337B10.blk rfl))))))))))

theorem d_ne : (24733171839930748519871013111305663791323667431781439313461501934705985148391556 : Int) ≠ 0 := by
  intro h
  have h' : false = true := congrArg (fun z : Int => Nat.beq z.natAbs 0) h
  exact Bool.noConfusion h'

/-- Every g of length 168 with A g = 0 is zero. -/
theorem kernel (g : List Int) (hg : g.length = 168) (h0 : mv A g = zeros 168) : g = zeros 168 :=
  kernel_zero 168 24733171839930748519871013111305663791323667431781439313461501934705985148391556 d_ne A B len cert g hg h0

set_option maxRecDepth 100000 in
theorem delta : deltaOK 336 168 = true := rfl

/-- **Balanced ⇒ pairs for p = 337.** A list with entries in (0, 337) that is balanced for 1 ≤ t ≤ 168
    has as many copies of x as of 337 − x for every 1 ≤ x ≤ 168 (any length). -/
theorem pairs (c : List Nat) (hr : ∀ y, y ∈ c → 0 < y ∧ y < 337)
    (hb : ∀ t, 1 ≤ t → t < 1 + 168 → tsum 337 t c + tsum 337 t c = c.length * 337) :
    (rng 1 168).all (fun x => Nat.beq (cnt x c) (cnt (337 - x) c)) = true :=
  pairs_of_bal 336 168 24733171839930748519871013111305663791323667431781439313461501934705985148391556 d_ne A B len cert A_def delta c hr hb

end MailletCert337

#print axioms MailletCert337.A_def
#print axioms MailletCert337.len
#print axioms MailletCert337.cert
#print axioms MailletCert337.d_ne
#print axioms MailletCert337.kernel
#print axioms MailletCert337.delta
#print axioms MailletCert337.pairs
