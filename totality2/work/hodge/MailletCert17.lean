/-
  hodge/MailletCert17.lean — T41 (goals G849b, G849c): for p = 17 the 8 × 8 matrix A[t][x] = 2⟨t x⟩ − p (1 ≤ t, x ≤ 8)
  is invertible over ℚ: an integer matrix B with B · A = d · I, d = 34 (tools/maillet_cert.py). With the finite
  check deltaOK and hodge/MailletBridge: every balanced list with entries in (0, 17) is a union of complementary
  pairs, at every length. Lean 4 core, rfl.
-/
import hodge.MailletBridge

set_option maxHeartbeats 0

namespace MailletCert17
open MailletLin MailletBridge

def A : List (List Int) := [
  [-15, -13, -11, -9, -7, -5, -3, -1],
  [-13, -9, -5, -1, 3, 7, 11, 15],
  [-11, -5, 1, 7, 13, -15, -9, -3],
  [-9, -1, 7, 15, -11, -3, 5, 13],
  [-7, 3, 13, -11, -1, 9, -15, -5],
  [-5, 7, -15, -3, 9, -13, -1, 11],
  [-3, 11, -9, 5, -15, -1, 13, -7],
  [-1, 15, -3, 13, -5, 11, -7, 9]]

def B : List (List Int) := [
  [0, -1, -1, 0, -1, 0, -1, 0],
  [-1, 0, 0, 0, 1, 1, 1, 0],
  [-1, 0, 0, 1, 1, 0, 0, -1],
  [0, 0, 1, 0, -1, -1, 0, 1],
  [-1, 1, 1, -1, 0, 0, 0, 0],
  [0, 1, 0, -1, 0, -1, 0, 1],
  [-1, 1, 0, 0, 0, 0, 1, -1],
  [0, 0, -1, 1, 0, 1, -1, 0]]

theorem A_def : A = (rng 1 8).map (fun t => rowA (16 + 1) t (rng 1 8)) := rfl
theorem len : allLen 8 A = true := rfl
set_option maxRecDepth 100000 in
theorem cert : lcs 8 B A = sid 34 8 := rfl

theorem d_ne : (34 : Int) ≠ 0 := by
  intro h
  have h' : false = true := congrArg (fun z : Int => Nat.beq z.natAbs 0) h
  exact Bool.noConfusion h'

/-- Every g of length 8 with A g = 0 is zero. -/
theorem kernel (g : List Int) (hg : g.length = 8) (h0 : mv A g = zeros 8) : g = zeros 8 :=
  kernel_zero 8 34 d_ne A B len cert g hg h0

set_option maxRecDepth 100000 in
theorem delta : deltaOK 16 8 = true := rfl

/-- **Balanced ⇒ pairs for p = 17.** A list with entries in (0, 17) that is balanced for 1 ≤ t ≤ 8
    has as many copies of x as of 17 − x for every 1 ≤ x ≤ 8 (any length). -/
theorem pairs (c : List Nat) (hr : ∀ y, y ∈ c → 0 < y ∧ y < 17)
    (hb : ∀ t, 1 ≤ t → t < 1 + 8 → tsum 17 t c + tsum 17 t c = c.length * 17) :
    (rng 1 8).all (fun x => Nat.beq (cnt x c) (cnt (17 - x) c)) = true :=
  pairs_of_bal 16 8 34 d_ne A B len cert A_def delta c hr hb

end MailletCert17

#print axioms MailletCert17.A_def
#print axioms MailletCert17.len
#print axioms MailletCert17.cert
#print axioms MailletCert17.d_ne
#print axioms MailletCert17.kernel
#print axioms MailletCert17.delta
#print axioms MailletCert17.pairs
