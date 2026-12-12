/-
  hodge/MailletCert31.lean — T41 (goals G849b, G849c): for p = 31 the 15 × 15 matrix A[t][x] = 2⟨t x⟩ − p (1 ≤ t, x ≤ 15)
  is invertible over ℚ: an integer matrix B with B · A = d · I, d = 558 (tools/maillet_cert.py). With the finite
  check deltaOK and hodge/MailletBridge: every balanced list with entries in (0, 31) is a union of complementary
  pairs, at every length. Lean 4 core, rfl.
-/
import hodge.MailletBridge

set_option maxHeartbeats 0

namespace MailletCert31
open MailletLin MailletBridge

def A : List (List Int) := [
  [-29, -27, -25, -23, -21, -19, -17, -15, -13, -11, -9, -7, -5, -3, -1],
  [-27, -23, -19, -15, -11, -7, -3, 1, 5, 9, 13, 17, 21, 25, 29],
  [-25, -19, -13, -7, -1, 5, 11, 17, 23, 29, -27, -21, -15, -9, -3],
  [-23, -15, -7, 1, 9, 17, 25, -29, -21, -13, -5, 3, 11, 19, 27],
  [-21, -11, -1, 9, 19, 29, -23, -13, -3, 7, 17, 27, -25, -15, -5],
  [-19, -7, 5, 17, 29, -21, -9, 3, 15, 27, -23, -11, 1, 13, 25],
  [-17, -3, 11, 25, -23, -9, 5, 19, -29, -15, -1, 13, 27, -21, -7],
  [-15, 1, 17, -29, -13, 3, 19, -27, -11, 5, 21, -25, -9, 7, 23],
  [-13, 5, 23, -21, -3, 15, -29, -11, 7, 25, -19, -1, 17, -27, -9],
  [-11, 9, 29, -13, 7, 27, -15, 5, 25, -17, 3, 23, -19, 1, 21],
  [-9, 13, -27, -5, 17, -23, -1, 21, -19, 3, 25, -15, 7, 29, -11],
  [-7, 17, -21, 3, 27, -11, 13, -25, -1, 23, -15, 9, -29, -5, 19],
  [-5, 21, -15, 11, -25, 1, 27, -9, 17, -19, 7, -29, -3, 23, -13],
  [-3, 25, -9, 19, -15, 13, -21, 7, -27, 1, 29, -5, 23, -11, 17],
  [-1, 29, -3, 27, -5, 25, -7, 23, -9, 21, -11, 19, -13, 17, -15]]

def B : List (List Int) := [
  [-1, -1, -2, -1, -4, -2, -7, -1, -4, -4, -5, -2, -5, 2, 1],
  [-1, -1, -2, -1, -4, -2, 2, -1, 5, 5, 4, 7, 4, 2, 1],
  [-2, -2, -4, -2, 1, 5, 4, 7, 1, 1, -1, -4, -1, -5, 2],
  [-1, -1, -2, -1, 5, 7, 2, -1, -4, -4, -5, -2, 4, 2, 1],
  [-4, -4, 1, 5, 2, 1, -1, -4, 2, 2, 7, 1, -2, -1, -5],
  [-2, -2, 5, 7, 1, -4, -5, -2, 1, 1, -1, -4, -1, 4, 2],
  [-7, 2, 4, 2, -1, -5, 5, 2, -1, -1, 1, 4, 1, -4, -2],
  [-1, -1, 7, -1, -4, -2, 2, -1, -4, 5, 4, -2, -5, 2, 1],
  [-4, 5, 1, -4, 2, 1, -1, -4, 2, 2, -2, 1, 7, -1, -5],
  [-4, 5, 1, -4, 2, 1, -1, 5, 2, -7, -2, 1, -2, -1, 4],
  [-5, 4, -1, -5, 7, -1, 1, 4, -2, -2, 2, -1, 2, 1, -4],
  [-2, 7, -4, -2, 1, -4, 4, -2, 1, 1, -1, 5, -1, -5, 2],
  [-5, 4, -1, 4, -2, -1, 1, -5, 7, -2, 2, -1, 2, 1, -4],
  [2, 2, -5, 2, -1, 4, -4, 2, -1, -1, 1, -5, 1, -4, 7],
  [1, 1, 2, 1, -5, 2, -2, 1, -5, 4, -4, 2, -4, 7, -1]]

theorem A_def : A = (rng 1 15).map (fun t => rowA (30 + 1) t (rng 1 15)) := rfl
theorem len : allLen 15 A = true := rfl
set_option maxRecDepth 100000 in
theorem cert : lcs 15 B A = sid 558 15 := rfl

theorem d_ne : (558 : Int) ≠ 0 := by
  intro h
  have h' : false = true := congrArg (fun z : Int => Nat.beq z.natAbs 0) h
  exact Bool.noConfusion h'

/-- Every g of length 15 with A g = 0 is zero. -/
theorem kernel (g : List Int) (hg : g.length = 15) (h0 : mv A g = zeros 15) : g = zeros 15 :=
  kernel_zero 15 558 d_ne A B len cert g hg h0

set_option maxRecDepth 100000 in
theorem delta : deltaOK 30 15 = true := rfl

/-- **Balanced ⇒ pairs for p = 31.** A list with entries in (0, 31) that is balanced for 1 ≤ t ≤ 15
    has as many copies of x as of 31 − x for every 1 ≤ x ≤ 15 (any length). -/
theorem pairs (c : List Nat) (hr : ∀ y, y ∈ c → 0 < y ∧ y < 31)
    (hb : ∀ t, 1 ≤ t → t < 1 + 15 → tsum 31 t c + tsum 31 t c = c.length * 31) :
    (rng 1 15).all (fun x => Nat.beq (cnt x c) (cnt (31 - x) c)) = true :=
  pairs_of_bal 30 15 558 d_ne A B len cert A_def delta c hr hb

end MailletCert31

#print axioms MailletCert31.A_def
#print axioms MailletCert31.len
#print axioms MailletCert31.cert
#print axioms MailletCert31.d_ne
#print axioms MailletCert31.kernel
#print axioms MailletCert31.delta
#print axioms MailletCert31.pairs
