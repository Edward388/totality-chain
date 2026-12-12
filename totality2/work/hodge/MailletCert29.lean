/-
  hodge/MailletCert29.lean — T41 (goals G849b, G849c): for p = 29 the 14 × 14 matrix A[t][x] = 2⟨t x⟩ − p (1 ≤ t, x ≤ 14)
  is invertible over ℚ: an integer matrix B with B · A = d · I, d = 116 (tools/maillet_cert.py). With the finite
  check deltaOK and hodge/MailletBridge: every balanced list with entries in (0, 29) is a union of complementary
  pairs, at every length. Lean 4 core, rfl.
-/
import hodge.MailletBridge

set_option maxHeartbeats 0

namespace MailletCert29
open MailletLin MailletBridge

def A : List (List Int) := [
  [-27, -25, -23, -21, -19, -17, -15, -13, -11, -9, -7, -5, -3, -1],
  [-25, -21, -17, -13, -9, -5, -1, 3, 7, 11, 15, 19, 23, 27],
  [-23, -17, -11, -5, 1, 7, 13, 19, 25, -27, -21, -15, -9, -3],
  [-21, -13, -5, 3, 11, 19, 27, -23, -15, -7, 1, 9, 17, 25],
  [-19, -9, 1, 11, 21, -27, -17, -7, 3, 13, 23, -25, -15, -5],
  [-17, -5, 7, 19, -27, -15, -3, 9, 21, -25, -13, -1, 11, 23],
  [-15, -1, 13, 27, -17, -3, 11, 25, -19, -5, 9, 23, -21, -7],
  [-13, 3, 19, -23, -7, 9, 25, -17, -1, 15, -27, -11, 5, 21],
  [-11, 7, 25, -15, 3, 21, -19, -1, 17, -23, -5, 13, -27, -9],
  [-9, 11, -27, -7, 13, -25, -5, 15, -23, -3, 17, -21, -1, 19],
  [-7, 15, -21, 1, 23, -13, 9, -27, -5, 17, -19, 3, 25, -11],
  [-5, 19, -15, 9, -25, -1, 23, -11, 13, -21, 3, 27, -7, 17],
  [-3, 23, -9, 17, -15, 11, -21, 5, -27, -1, 25, -7, 19, -13],
  [-1, 27, -3, 25, -5, 23, -7, 21, -9, 19, -11, 17, -13, 15]]

def B : List (List Int) := [
  [0, -1, -1, 0, -1, 0, -1, -1, -1, 0, -1, 0, -1, 0],
  [-1, 0, 0, -1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0],
  [-1, 0, -1, 0, 0, 1, 1, 1, 1, 0, 0, -1, 0, -1],
  [0, -1, 0, 1, 1, 1, 0, -1, -1, -1, 0, 0, 0, 1],
  [-1, 0, 0, 1, 0, 0, 0, -1, 1, 1, 1, -1, -1, 0],
  [0, 0, 1, 1, 0, -1, -1, 0, 0, -1, -1, 0, 1, 1],
  [-1, 0, 1, 0, 0, -1, 1, 1, -1, 0, 0, 1, 0, -1],
  [-1, 1, 1, -1, -1, 0, 1, 0, 0, 1, 0, -1, 0, 0],
  [-1, 1, 1, -1, 1, 0, -1, 0, 0, -1, 0, 1, 0, 0],
  [0, 1, 0, -1, 1, -1, 0, 1, -1, -1, 0, 0, 0, 1],
  [-1, 1, 0, 0, 1, -1, 0, 0, 0, 0, -1, 1, 1, -1],
  [0, 1, -1, 0, -1, 0, 1, -1, 1, 0, 1, 0, -1, 0],
  [-1, 1, 0, 0, -1, 1, 0, 0, 0, 0, 1, -1, 1, -1],
  [0, 0, -1, 1, 0, 1, -1, 0, 0, 1, -1, 0, -1, 1]]

theorem A_def : A = (rng 1 14).map (fun t => rowA (28 + 1) t (rng 1 14)) := rfl
theorem len : allLen 14 A = true := rfl
set_option maxRecDepth 100000 in
theorem cert : lcs 14 B A = sid 116 14 := rfl

theorem d_ne : (116 : Int) ≠ 0 := by
  intro h
  have h' : false = true := congrArg (fun z : Int => Nat.beq z.natAbs 0) h
  exact Bool.noConfusion h'

/-- Every g of length 14 with A g = 0 is zero. -/
theorem kernel (g : List Int) (hg : g.length = 14) (h0 : mv A g = zeros 14) : g = zeros 14 :=
  kernel_zero 14 116 d_ne A B len cert g hg h0

set_option maxRecDepth 100000 in
theorem delta : deltaOK 28 14 = true := rfl

/-- **Balanced ⇒ pairs for p = 29.** A list with entries in (0, 29) that is balanced for 1 ≤ t ≤ 14
    has as many copies of x as of 29 − x for every 1 ≤ x ≤ 14 (any length). -/
theorem pairs (c : List Nat) (hr : ∀ y, y ∈ c → 0 < y ∧ y < 29)
    (hb : ∀ t, 1 ≤ t → t < 1 + 14 → tsum 29 t c + tsum 29 t c = c.length * 29) :
    (rng 1 14).all (fun x => Nat.beq (cnt x c) (cnt (29 - x) c)) = true :=
  pairs_of_bal 28 14 116 d_ne A B len cert A_def delta c hr hb

end MailletCert29

#print axioms MailletCert29.A_def
#print axioms MailletCert29.len
#print axioms MailletCert29.cert
#print axioms MailletCert29.d_ne
#print axioms MailletCert29.kernel
#print axioms MailletCert29.delta
#print axioms MailletCert29.pairs
