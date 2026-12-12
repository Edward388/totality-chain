/-
  hodge/MailletCert19.lean — T41 (goals G849b, G849c): for p = 19 the 9 × 9 matrix A[t][x] = 2⟨t x⟩ − p (1 ≤ t, x ≤ 9)
  is invertible over ℚ: an integer matrix B with B · A = d · I, d = 38 (tools/maillet_cert.py). With the finite
  check deltaOK and hodge/MailletBridge: every balanced list with entries in (0, 19) is a union of complementary
  pairs, at every length. Lean 4 core, rfl.
-/
import hodge.MailletBridge

set_option maxHeartbeats 0

namespace MailletCert19
open MailletLin MailletBridge

def A : List (List Int) := [
  [-17, -15, -13, -11, -9, -7, -5, -3, -1],
  [-15, -11, -7, -3, 1, 5, 9, 13, 17],
  [-13, -7, -1, 5, 11, 17, -15, -9, -3],
  [-11, -3, 5, 13, -17, -9, -1, 7, 15],
  [-9, 1, 11, -17, -7, 3, 13, -15, -5],
  [-7, 5, 17, -9, 3, 15, -11, 1, 13],
  [-5, 9, -15, -1, 13, -11, 3, 17, -7],
  [-3, 13, -9, 7, -15, 1, 17, -5, 11],
  [-1, 17, -3, 15, -5, 13, -7, 11, -9]]

def B : List (List Int) := [
  [0, 0, -1, -1, -1, 0, -1, 0, 0],
  [0, -1, 0, 0, 0, 1, 1, 1, 0],
  [-1, 0, 0, 1, 1, 0, 0, -1, 0],
  [-1, 0, 1, 1, 0, -1, 0, 0, 0],
  [-1, 0, 1, 0, 0, 0, 1, 0, -1],
  [0, 1, 0, -1, 0, 0, -1, 0, 1],
  [-1, 1, 0, 0, 1, -1, 0, 0, 0],
  [0, 1, -1, 0, 0, 0, 0, -1, 1],
  [0, 0, 0, 0, -1, 1, 0, 1, -1]]

theorem A_def : A = (rng 1 9).map (fun t => rowA (18 + 1) t (rng 1 9)) := rfl
theorem len : allLen 9 A = true := rfl
set_option maxRecDepth 100000 in
theorem cert : lcs 9 B A = sid 38 9 := rfl

theorem d_ne : (38 : Int) ≠ 0 := by
  intro h
  have h' : false = true := congrArg (fun z : Int => Nat.beq z.natAbs 0) h
  exact Bool.noConfusion h'

/-- Every g of length 9 with A g = 0 is zero. -/
theorem kernel (g : List Int) (hg : g.length = 9) (h0 : mv A g = zeros 9) : g = zeros 9 :=
  kernel_zero 9 38 d_ne A B len cert g hg h0

set_option maxRecDepth 100000 in
theorem delta : deltaOK 18 9 = true := rfl

/-- **Balanced ⇒ pairs for p = 19.** A list with entries in (0, 19) that is balanced for 1 ≤ t ≤ 9
    has as many copies of x as of 19 − x for every 1 ≤ x ≤ 9 (any length). -/
theorem pairs (c : List Nat) (hr : ∀ y, y ∈ c → 0 < y ∧ y < 19)
    (hb : ∀ t, 1 ≤ t → t < 1 + 9 → tsum 19 t c + tsum 19 t c = c.length * 19) :
    (rng 1 9).all (fun x => Nat.beq (cnt x c) (cnt (19 - x) c)) = true :=
  pairs_of_bal 18 9 38 d_ne A B len cert A_def delta c hr hb

end MailletCert19

#print axioms MailletCert19.A_def
#print axioms MailletCert19.len
#print axioms MailletCert19.cert
#print axioms MailletCert19.d_ne
#print axioms MailletCert19.kernel
#print axioms MailletCert19.delta
#print axioms MailletCert19.pairs
