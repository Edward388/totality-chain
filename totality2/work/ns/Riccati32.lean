/-
  ns/Riccati32.lean — T37 cycle 114: the discrete Riccati comparison with exponent 3/2 (square-root free).

  Lean 4 core plus the shared lib/OField (ordered field: totality, antisymmetry, inverses), lib/Gronwall
  (le arithmetic). [DecidableEq R] is a hypothesis on R (no classical logic).
    sq_le_mono   0 ≤ Y, y² ≤ Y²  ⇒  y ≤ Y
    riccati32    z_{k+1} ≤ z_k + y_k,  y_k² ≤ δ² z_k³,  z ≥ 0,  z_0 ≤ B,  Y ≥ 0, Y² = δ²(2B)³,  N·Y ≤ B
                 ⇒  z_k ≤ 2B for k ≤ N
  The H²-type local existence time N h ≈ B/(δ(2B)^{3/2}) for Z' ≤ C Z^{3/2} (Z = ‖Δu‖², with TriadH2).
-/
import lib.OField

namespace Riccati32
open DetChain LibRing LibCS LibGron LibOF

variable {R : Type} (K : CRing R) (P : Pos K)

theorem sq_le_mono [DecidableEq R] (F : OF K P) (y Y : R) (hY : P.nn Y) (h : le K P (K.mul y y) (K.mul Y Y)) : le K P y Y := by
  unfold le at *
  cases F.total (sub K Y y) with
  | inl hh => exact hh
  | inr hh =>
    -- d = y − Y ≥ 0
    have hd : P.nn (sub K y Y) := by rw [show sub K y Y = K.neg (sub K Y y) by lib_ring]; exact hh
    -- d(y + Y) = y² − Y² ≥ 0 and ≤ 0  ⇒ = 0
    have hyY : P.nn (K.add y Y) := by
      rw [show K.add y Y = K.add (sub K y Y) (K.add Y Y) by lib_ring]
      exact P.nn_add _ _ hd (P.nn_add _ _ hY hY)
    have p1 : P.nn (sub K (K.mul y y) (K.mul Y Y)) := by
      rw [show sub K (K.mul y y) (K.mul Y Y) = K.mul (sub K y Y) (K.add y Y) by lib_ring]
      exact P.nn_mul _ _ hd hyY
    have z := F.antisymm _ p1 (by rw [show K.neg (sub K (K.mul y y) (K.mul Y Y)) = sub K (K.mul Y Y) (K.mul y y) by lib_ring]; exact h)
    by_cases hs : K.add y Y = K.zero
    · -- y = −Y: Y − y = Y + Y ≥ 0
      rw [show sub K Y y = K.add (K.add Y Y) (K.neg (K.add y Y)) by lib_ring, hs,
        show K.add (K.add Y Y) (K.neg K.zero) = K.add Y Y by lib_ring]
      exact P.nn_add _ _ hY hY
    · -- d = (y² − Y²)·(y + Y)⁻¹ = 0
      have hi := F.mul_inv _ hs
      have d0 : sub K y Y = K.zero := by
        rw [show sub K y Y = K.mul (K.mul (sub K y Y) (K.add y Y)) (F.inv (K.add y Y)) by
          rw [K.mul_assoc, hi]; lib_ring]
        rw [show K.mul (sub K y Y) (K.add y Y) = sub K (K.mul y y) (K.mul Y Y) by lib_ring, z]; lib_ring
      rw [show sub K Y y = K.neg (sub K y Y) by lib_ring, d0, show K.neg K.zero = K.zero by lib_ring]
      exact P.nn_zero

theorem castN_add (a : Nat) : ∀ b, castN K (a + b) = K.add (castN K a) (castN K b)
  | 0 => by show castN K a = K.add (castN K a) K.zero; lib_ring
  | b + 1 => by
    show K.add K.one (castN K (a + b)) = K.add (castN K a) (K.add K.one (castN K b))
    rw [castN_add a b]; lib_ring

theorem le_mul2 {a b c d : R} (ha : P.nn a) (hc : P.nn c) (h1 : le K P a b) (h2 : le K P c d) :
    le K P (K.mul a c) (K.mul b d) := by
  unfold le at *
  rw [show sub K (K.mul b d) (K.mul a c) = K.add (K.mul (sub K b a) (K.add (sub K d c) c)) (K.mul a (sub K d c)) by lib_ring]
  exact P.nn_add _ _ (P.nn_mul _ _ h1 (by
    rw [show K.add (sub K d c) c = d by lib_ring]
    have : P.nn (K.add (sub K d c) c) := P.nn_add _ _ h2 hc
    rw [show K.add (sub K d c) c = d by lib_ring] at this; exact this)) (P.nn_mul _ _ ha h2)

theorem castN_le (Y : R) (hY : P.nn Y) {k N : Nat} (h : k ≤ N) :
    le K P (K.mul (castN K k) Y) (K.mul (castN K N) Y) := by
  have ⟨j, hj⟩ := Nat.le.dest h
  unfold le
  rw [← hj, show sub K (K.mul (castN K (k + j)) Y) (K.mul (castN K k) Y) = K.mul (castN K j) Y by
    rw [castN_add K k j]; lib_ring]
  exact P.nn_mul _ _ (nn_castN K P j) hY

/-- **Riccati with exponent 3/2.** -/
theorem riccati32 [DecidableEq R] (F : OF K P) (z y : Nat → R) (D B Y : R) (N : Nat)
    (hz : ∀ k, P.nn (z k)) (hD : P.nn D) (hY : P.nn Y) (hB : P.nn B)
    (step : ∀ k, le K P (z (k + 1)) (K.add (z k) (y k)))
    (hy : ∀ k, le K P (K.mul (y k) (y k)) (K.mul D (K.mul (z k) (K.mul (z k) (z k)))))
    (hYdef : K.mul Y Y = K.mul D (K.mul (K.add B B) (K.mul (K.add B B) (K.add B B))))
    (h0 : le K P (z 0) B) (hN : le K P (K.mul (castN K N) Y) B) :
    ∀ k, k ≤ N → le K P (z k) (K.add B (K.mul (castN K k) Y)) := by
  intro k
  induction k with
  | zero => intro _; rw [show K.add B (K.mul (castN K 0) Y) = B by show K.add B (K.mul K.zero Y) = B; lib_ring]; exact h0
  | succ k ih =>
    intro hk
    have ihk := ih (Nat.le_of_succ_le hk)
    -- z_k ≤ 2B
    have z2 : le K P (z k) (K.add B B) := le_trans K P ihk (le_trans K P (by
        unfold le; rw [show sub K (K.add B (K.mul (castN K N) Y)) (K.add B (K.mul (castN K k) Y))
          = sub K (K.mul (castN K N) Y) (K.mul (castN K k) Y) by lib_ring]
        exact castN_le K P Y hY (Nat.le_of_succ_le hk)) (by
        unfold le at hN ⊢; rw [show sub K (K.add B B) (K.add B (K.mul (castN K N) Y)) = sub K B (K.mul (castN K N) Y) by lib_ring]
        exact hN))
    have B2 : P.nn (K.add B B) := P.nn_add _ _ hB hB
    have c3 : le K P (K.mul D (K.mul (z k) (K.mul (z k) (z k))))
        (K.mul D (K.mul (K.add B B) (K.mul (K.add B B) (K.add B B)))) :=
      le_mul_left K P hD (le_mul2 K P (hz k) (P.nn_mul _ _ (hz k) (hz k)) z2
        (le_mul2 K P (hz k) (hz k) z2 z2))
    have yY : le K P (y k) Y := sq_le_mono K P F (y k) Y hY (by rw [hYdef]; exact le_trans K P (hy k) c3)
    refine le_trans K P (step k) ?_
    have := le_add2 K P ihk yY
    refine le_trans K P this ?_
    rw [show K.add (K.add B (K.mul (castN K k) Y)) Y = K.add B (K.mul (castN K (k + 1)) Y) by
      show _ = K.add B (K.mul (K.add K.one (castN K k)) Y); lib_ring]
    exact le_refl K P _

end Riccati32

#print axioms Riccati32.sq_le_mono
#print axioms Riccati32.castN_add
#print axioms Riccati32.le_mul2
#print axioms Riccati32.castN_le
#print axioms Riccati32.riccati32
