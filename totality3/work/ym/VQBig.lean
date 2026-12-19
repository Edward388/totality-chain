/-
  ym/VQBig — T45, W-pos single-ball route (W1, large L): a numeric lower bound for Q = Z^(D²), Z = 1 − x, when
  D ≥ 47 and (D+4)²x ≤ 3 (so Q ≈ e^(−3) at worst):
      nat_sq_le   a ≤ b  ⇒  a·a ≤ b·b
      ex_chunk    0 < m  ⇒  ∃ k, n ≤ k·m ∧ k·m < n + m
      cN_le       a ≤ b  ⇒  cN a ≤ cN b
      pw_mulD     (a·b)^n = a^n·b^n;     pw_cN   (cN a)^n = cN (a^n)
      x_small     D ≥ 47, (D+4)²x ≤ 3  ⇒  800x ≤ 1
      q_big       4494^48 ≤ 100^48·(48^48·Z^(D²))     (chunks of 48: Z^(D²) ≥ Z^(48k) ≥ ((45 − 48x)/48)^48)
  Lean 4 core only, no axioms.
-/
import ym.VQChunk
import ym.B2Box

namespace VQBig

open DetChain LibRing SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : YMChain.ORing K)

theorem nat_sq_le {a b : Nat} (h : a ≤ b) : a * a ≤ b * b := by
  cases VQChunk.le_ex h with
  | intro j hj =>
    rw [hj, show (a + j) * (a + j) = a * a + (2 * a + j) * j by lib_nat]
    exact Nat.le_add_right _ _

theorem ex_chunk (m : Nat) (hm : 0 < m) : ∀ n, ∃ k, n ≤ k * m ∧ k * m < n + m
  | 0 => ⟨0, Nat.zero_le _, by rw [show (0 : Nat) * m = 0 by lib_nat, show 0 + m = m by lib_nat]; exact hm⟩
  | n + 1 => by
    cases ex_chunk m hm n with
    | intro k hk =>
      cases Nat.lt_or_ge n (k * m) with
      | inl hl =>
        refine ⟨k, hl, ?_⟩
        have e : n + 1 + m = (n + m) + 1 := by lib_nat
        rw [e]
        exact Nat.lt_succ_of_lt hk.2
      | inr hg =>
        have he : k * m = n := Nat.le_antisymm hg hk.1
        refine ⟨k + 1, ?_, ?_⟩
        · rw [show (k + 1) * m = k * m + m by lib_nat, he]
          exact Nat.add_le_add_left hm n
        · rw [show (k + 1) * m = k * m + m by lib_nat, he, show n + 1 + m = (n + m) + 1 by lib_nat]
          exact Nat.lt_succ_self _

theorem cN_le (h1 : O.le K.zero K.one) (a b : Nat) (h : a ≤ b) : O.le (cN K a) (cN K b) := by
  cases VQChunk.le_ex h with
  | intro j hj =>
    rw [hj, SU2Char.cN_add K a j]
    have t := O.add_le_add _ _ _ _ (O.le_refl (cN K a)) (SU2CharExp.cN_nn K O h1 j)
    rw [show K.add (cN K a) K.zero = cN K a by lib_ring] at t
    exact t

theorem pw_mulD (a b : R) : ∀ n, pw K (K.mul a b) n = K.mul (pw K a n) (pw K b n)
  | 0 => by show K.one = K.mul K.one K.one; lib_ring
  | n + 1 => by
    show K.mul (pw K (K.mul a b) n) (K.mul a b) = K.mul (K.mul (pw K a n) a) (K.mul (pw K b n) b)
    rw [pw_mulD a b n]
    generalize pw K a n = p
    generalize pw K b n = q
    lib_ring

theorem pw_cN (a : Nat) : ∀ n, pw K (cN K a) n = cN K (a ^ n)
  | 0 => by show K.one = cN K 1; show K.one = K.add K.one K.zero; lib_ring
  | n + 1 => by
    show K.mul (pw K (cN K a) n) (cN K a) = cN K (a ^ n * a)
    rw [pw_cN a n, SU2CharExp.cN_mul K (a ^ n) a]

/-- multiply a bound on c·x by a constant: cN a ≤ cN b and 0 ≤ x ⇒ cN a·x ≤ cN b·x -/
theorem cx_le (h1 : O.le K.zero K.one) (a b : Nat) (h : a ≤ b) (x : R) (hx : O.le K.zero x) :
    O.le (K.mul (cN K a) x) (K.mul (cN K b) x) :=
  O.mul_le_mul_right _ _ _ (cN_le K O h1 a b h) hx

/-- from c·(a·x) ≤ c·1 with c = cN (k+1) cancel c -/
theorem cancel (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (k : Nat) (u v : R)
    (h : O.le (K.mul (cN K (k + 1)) u) (K.mul (cN K (k + 1)) v)) : O.le u v := by
  have p := B2Box.pos_succ K O h1 h10 k
  rw [K.mul_comm (cN K (k + 1)) u, K.mul_comm (cN K (k + 1)) v] at h
  exact O.pos_cancel _ _ _ p.1 p.2 h

theorem x_small (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (D : Nat) (x : R) (hD : 47 ≤ D) (hx : O.le K.zero x)
    (hv : O.le (K.mul (cN K ((D + 4) * (D + 4))) x) (cN K 3)) : O.le (K.mul (cN K 800) x) K.one := by
  have h51 : 51 * 51 ≤ (D + 4) * (D + 4) := nat_sq_le (Nat.add_le_add_right hD 4)
  have t := O.le_trans _ _ _ (cx_le K O h1 2400 ((D + 4) * (D + 4)) (Nat.le_trans (by decide) h51) x hx) hv
  apply cancel K O h1 h10 2
  have e1 : K.mul (cN K (2 + 1)) (K.mul (cN K 800) x) = K.mul (cN K 2400) x := by
    unfold SU2Char.cN
    ring_z
  have e2 : K.mul (cN K (2 + 1)) K.one = cN K 3 := by
    unfold SU2Char.cN
    ring_z
  rw [e1, e2]
  exact t

/-- **Q = Z^(D²) ≥ 4494^48 / (100·48)^48 ≈ 0.0423** -/
theorem q_big (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (D : Nat) (x : R) (hD : 47 ≤ D) (hx : O.le K.zero x)
    (hv : O.le (K.mul (cN K ((D + 4) * (D + 4))) x) (cN K 3)) :
    O.le (cN K (4494 ^ 48)) (K.mul (cN K (100 ^ 48)) (K.mul (cN K (48 ^ 48)) (pw K (K.add K.one (K.neg x)) (D * D)))) := by
  have h800 := x_small K O h1 h10 D x hD hx hv
  -- x ≤ 1
  have hx1 : O.le x K.one := by
    have t := O.add_le_add _ _ _ _ (O.le_refl x) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 799) hx)
    rw [show K.add x K.zero = x by lib_ring,
      show K.add x (K.mul (cN K 799) x) = K.mul (cN K 800) x by unfold SU2Char.cN; ring_z] at t
    exact O.le_trans _ _ _ t h800
  have hZ0 : O.le K.zero (K.add K.one (K.neg x)) := by
    have t := O.add_le_add _ _ _ _ hx1 (O.le_refl (K.neg x))
    rw [show K.add x (K.neg x) = K.zero by lib_ring] at t
    exact t
  have hZ1 : O.le (K.add K.one (K.neg x)) K.one := by
    have t := O.add_le_add _ _ _ _ (O.le_refl K.one) (R2aAbs.negnp K O x hx)
    rw [show K.add K.one K.zero = K.one by lib_ring] at t
    exact t
  cases ex_chunk 48 (by decide) (D * D) with
  | intro k hk =>
    -- 48k·x ≤ 3 + 48x
    have hDD : D * D ≤ (D + 4) * (D + 4) := nat_sq_le (Nat.le_add_right D 4)
    have hk1 : O.le (K.mul (cN K (k * 48)) x) (K.add (cN K 3) (K.mul (cN K 48) x)) := by
      have a := cx_le K O h1 (k * 48) (D * D + 48) (Nat.le_of_lt hk.2) x hx
      have b := O.le_trans _ _ _ (cx_le K O h1 (D * D) ((D + 4) * (D + 4)) hDD x hx) hv
      have c := O.add_le_add _ _ _ _ b (O.le_refl (K.mul (cN K 48) x))
      rw [SU2Char.cN_add K (D * D) 48] at a
      exact O.le_trans _ _ _ (O.le_trans _ _ _ a (R2aAbs.leq K O _ _ (by lib_ring))) c
    -- C = 45 − 48x ≤ 48·Z^k
    have hC : O.le (K.add (cN K 45) (K.neg (K.mul (cN K 48) x))) (K.mul (cN K 48) (pw K (K.add K.one (K.neg x)) k)) := by
      have bl := VQLow.bern_low K O h1 _ hZ0 hZ1 k
      rw [show K.add K.one (K.neg (K.add K.one (K.neg x))) = x by lib_ring] at bl
      have s := O.mul_le_mul_right _ _ _ bl (SU2CharExp.cN_nn K O h1 48)
      rw [K.mul_comm _ (cN K 48), K.mul_comm _ (cN K 48)] at s
      refine O.le_trans _ _ _ ?_ s
      have t := O.add_le_add _ _ _ _ hk1 (O.le_refl (K.add (cN K 45) (K.add (K.neg (K.mul (cN K 48) x)) (K.neg (K.mul (cN K (k * 48)) x)))))
      rw [SU2CharExp.cN_mul K k 48] at t
      have e1 : K.add (K.mul (K.mul (cN K k) (cN K 48)) x)
          (K.add (cN K 45) (K.add (K.neg (K.mul (cN K 48) x)) (K.neg (K.mul (K.mul (cN K k) (cN K 48)) x))))
          = K.add (cN K 45) (K.neg (K.mul (cN K 48) x)) := by
        generalize cN K k = ck
        unfold SU2Char.cN
        ring_z
      have e2 : K.add (K.add (cN K 3) (K.mul (cN K 48) x))
          (K.add (cN K 45) (K.add (K.neg (K.mul (cN K 48) x)) (K.neg (K.mul (K.mul (cN K k) (cN K 48)) x))))
          = K.mul (cN K 48) (K.add K.one (K.neg (K.mul (cN K k) x))) := by
        generalize cN K k = ck
        unfold SU2Char.cN
        ring_z
      rw [e1, e2] at t
      exact t
    have hC0 : O.le K.zero (K.add (cN K 45) (K.neg (K.mul (cN K 48) x))) := by
      have b := O.le_trans _ _ _ (cx_le K O h1 48 800 (by decide) x hx) h800
      have g : O.le K.zero (K.add K.one (K.neg (K.mul (cN K 48) x))) := by
        have s := O.add_le_add _ _ _ _ b (O.le_refl (K.neg (K.mul (cN K 48) x)))
        rw [show K.add (K.mul (cN K 48) x) (K.neg (K.mul (cN K 48) x)) = K.zero by lib_ring] at s
        exact s
      have s := O.add_le_add _ _ _ _ (SU2CharExp.cN_nn K O h1 44) g
      rw [show K.add K.zero K.zero = K.zero by lib_ring,
        show K.add (cN K 44) (K.add K.one (K.neg (K.mul (cN K 48) x))) = K.add (cN K 45) (K.neg (K.mul (cN K 48) x)) by
          unfold SU2Char.cN; ring_z] at s
      exact s
    -- C^48 ≤ 48^48 · Z^(k·48) ≤ 48^48 · Z^(D²)
    have p1 := VMonoB.pwm K O h1 _ _ hC0 hC 48
    rw [pw_mulD K _ _ 48, pw_cN K 48 48, VQLow.pw_pow K _ k 48] at p1
    cases VQChunk.le_ex hk.1 with
    | intro j hj =>
      rw [hj] at p1
      have d := O.mul_le_mul_right _ _ _ (VQChunk.pw_dec K O h1 _ hZ0 hZ1 (D * D) j) (SU2CharExp.cN_nn K O h1 (48 ^ 48))
      rw [K.mul_comm _ (cN K (48 ^ 48)), K.mul_comm _ (cN K (48 ^ 48))] at d
      have p2 := O.le_trans _ _ _ p1 d
      -- 4494 ≤ 100·C
      have hN : O.le (cN K 4494) (K.mul (cN K 100) (K.add (cN K 45) (K.neg (K.mul (cN K 48) x)))) := by
        have a := cx_le K O h1 4800 4800 (Nat.le_refl _) x hx
        have b : O.le (K.mul (cN K 4800) x) (cN K 6) := by
          have c := O.mul_le_mul_right _ _ _ h800 (SU2CharExp.cN_nn K O h1 6)
          rw [show K.mul (K.mul (cN K 800) x) (cN K 6) = K.mul (cN K 4800) x by unfold SU2Char.cN; ring_z,
            show K.mul K.one (cN K 6) = cN K 6 by lib_ring] at c
          exact c
        have t := O.add_le_add _ _ _ _ b (O.le_refl (K.add (cN K 4494) (K.neg (K.mul (cN K 4800) x))))
        rw [show K.add (K.mul (cN K 4800) x) (K.add (cN K 4494) (K.neg (K.mul (cN K 4800) x))) = cN K 4494 by lib_ring,
          show K.add (cN K 6) (K.add (cN K 4494) (K.neg (K.mul (cN K 4800) x)))
            = K.mul (cN K 100) (K.add (cN K 45) (K.neg (K.mul (cN K 48) x))) by unfold SU2Char.cN; ring_z] at t
        exact t
      have n0 : O.le K.zero (cN K 4494) := SU2CharExp.cN_nn K O h1 4494
      have p3 := VMonoB.pwm K O h1 _ _ n0 hN 48
      rw [pw_mulD K _ _ 48, pw_cN K 4494 48, pw_cN K 100 48] at p3
      have p4 := O.mul_le_mul_right _ _ _ p2 (SU2CharExp.cN_nn K O h1 (100 ^ 48))
      rw [K.mul_comm _ (cN K (100 ^ 48)), K.mul_comm _ (cN K (100 ^ 48))] at p4
      exact O.le_trans _ _ _ p3 p4

end VQBig

#print axioms VQBig.nat_sq_le
#print axioms VQBig.ex_chunk
#print axioms VQBig.cN_le
#print axioms VQBig.pw_mulD
#print axioms VQBig.pw_cN
#print axioms VQBig.cx_le
#print axioms VQBig.cancel
#print axioms VQBig.x_small
#print axioms VQBig.q_big
