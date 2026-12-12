/-
  hodge/MailletCert23.lean — T41 (goals G849b, G849c): for p = 23 the 11 × 11 matrix A[t][x] = 2⟨t x⟩ − p (1 ≤ t, x ≤ 11)
  is invertible over ℚ: an integer matrix B with B · A = d · I, d = 138 (tools/maillet_cert.py). With the finite
  check deltaOK and hodge/MailletBridge: every balanced list with entries in (0, 23) is a union of complementary
  pairs, at every length. Lean 4 core, rfl.
-/
import hodge.MailletBridge

set_option maxHeartbeats 0

namespace MailletCert23
open MailletLin MailletBridge

def A : List (List Int) := [
  [-21, -19, -17, -15, -13, -11, -9, -7, -5, -3, -1],
  [-19, -15, -11, -7, -3, 1, 5, 9, 13, 17, 21],
  [-17, -11, -5, 1, 7, 13, 19, -21, -15, -9, -3],
  [-15, -7, 1, 9, 17, -21, -13, -5, 3, 11, 19],
  [-13, -3, 7, 17, -19, -9, 1, 11, 21, -15, -5],
  [-11, 1, 13, -21, -9, 3, 15, -19, -7, 5, 17],
  [-9, 5, 19, -13, 1, 15, -17, -3, 11, -21, -7],
  [-7, 9, -21, -5, 11, -19, -3, 13, -17, -1, 15],
  [-5, 13, -15, 3, 21, -7, 11, -17, 1, 19, -9],
  [-3, 17, -9, 11, -15, 5, -21, -1, 19, -7, 13],
  [-1, 21, -3, 19, -5, 17, -7, 15, -9, 13, -11]]

def B : List (List Int) := [
  [-1, -1, -1, -1, -2, -1, -2, -1, -1, 1, -2],
  [-1, -1, -1, -1, 1, 2, 1, 2, 2, 1, 1],
  [-1, -1, -1, 2, 1, 2, 1, -1, -1, -2, 1],
  [-1, -1, 2, 2, 1, -1, -2, -1, -1, 1, 1],
  [-2, 1, 1, 1, -1, -2, 2, 1, 1, -1, -1],
  [-1, 2, 2, -1, -2, -1, 1, -1, -1, 1, 1],
  [-2, 1, 1, -2, 2, 1, -1, 1, 1, -1, -1],
  [-1, 2, -1, -1, 1, -1, 1, 2, -1, -2, 1],
  [-1, 2, -1, -1, 1, -1, 1, -1, 2, 1, -2],
  [1, 1, -2, 1, -1, 1, -1, -2, 1, -1, 2],
  [-2, 1, 1, 1, -1, 1, -1, 1, -2, 2, -1]]

theorem A_def : A = (rng 1 11).map (fun t => rowA (22 + 1) t (rng 1 11)) := rfl
theorem len : allLen 11 A = true := rfl
set_option maxRecDepth 100000 in
theorem cert : lcs 11 B A = sid 138 11 := rfl

theorem d_ne : (138 : Int) ≠ 0 := by
  intro h
  have h' : false = true := congrArg (fun z : Int => Nat.beq z.natAbs 0) h
  exact Bool.noConfusion h'

/-- Every g of length 11 with A g = 0 is zero. -/
theorem kernel (g : List Int) (hg : g.length = 11) (h0 : mv A g = zeros 11) : g = zeros 11 :=
  kernel_zero 11 138 d_ne A B len cert g hg h0

set_option maxRecDepth 100000 in
theorem delta : deltaOK 22 11 = true := rfl

/-- **Balanced ⇒ pairs for p = 23.** A list with entries in (0, 23) that is balanced for 1 ≤ t ≤ 11
    has as many copies of x as of 23 − x for every 1 ≤ x ≤ 11 (any length). -/
theorem pairs (c : List Nat) (hr : ∀ y, y ∈ c → 0 < y ∧ y < 23)
    (hb : ∀ t, 1 ≤ t → t < 1 + 11 → tsum 23 t c + tsum 23 t c = c.length * 23) :
    (rng 1 11).all (fun x => Nat.beq (cnt x c) (cnt (23 - x) c)) = true :=
  pairs_of_bal 22 11 138 d_ne A B len cert A_def delta c hr hb

end MailletCert23

#print axioms MailletCert23.A_def
#print axioms MailletCert23.len
#print axioms MailletCert23.cert
#print axioms MailletCert23.d_ne
#print axioms MailletCert23.kernel
#print axioms MailletCert23.delta
#print axioms MailletCert23.pairs
