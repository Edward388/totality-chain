/-
  lib/acc/AccMod2Affine.lean — T46 shared library, P vs NP cell 5' (round 296, W37 tool (j), mod-2 side). Avoids W44
  (zero sets only), W39 (no symmetrization) and W45 for this submodel (it removes a whole component, not a degree).
  The mod-2 component of a depth-2 MOD_6 ∘ MOD_2 formula is an affine form over F_2: Σ_j a_j x_j (+ constant, which must be
  0 at x = 0). If it vanishes on every input of Hamming weight q (q odd, n ≥ q + 1), then every coefficient a_j is even
  (lin_zero): weight-q inputs differing by one swap force a_t ≡ a_u, and the sum of q equal coefficients is q·a ≡ a.
  Hence for a MOD_q target the mod-2 component of such a formula vanishes identically, and the formula is in effect a
  MOD_3 ∘ MOD_2 formula (top read modulo 3) — the two-prime models of rounds 281/285 and Pnp2466–2470 apply.
    sw, sw_congr, swp, beq_ne, sw_diff, sw_point, sw_swap, md2_cancel, I0, sw_I0, sw_ones, sw_eqc, lin_zero
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ModN

namespace LibAccMod2Affine
open LibMod

/-- Σ_{k<n} a_k·[x_k]. -/
def sw (a : Nat → Nat) (x : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => sw a x n + cond (x n) (a n) 0

theorem sw_congr (a : Nat → Nat) (x y : Nat → Bool) : ∀ n, (∀ k, k < n → x k = y k) → sw a x n = sw a y n
  | 0, _ => rfl
  | n + 1, h => by
    show sw a x n + cond (x n) (a n) 0 = sw a y n + cond (y n) (a n) 0
    rw [sw_congr a x y n (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]

/-- the swap: remove t, add u. -/
def swp (x : Nat → Bool) (t u : Nat) (k : Nat) : Bool := (x k && !(Nat.beq k t)) || Nat.beq k u

theorem beq_ne {k t : Nat} (h : k ≠ t) : Nat.beq k t = false :=
  match hb : Nat.beq k t with
  | true => absurd (Nat.eq_of_beq_eq_true hb) h
  | false => rfl

theorem sw_diff (a : Nat → Nat) (x y : Nat → Bool) : ∀ n,
    sw a x n + sw a (fun k => y k && !x k) n = sw a y n + sw a (fun k => x k && !y k) n
  | 0 => rfl
  | n + 1 => by
    have ih := sw_diff a x y n
    show sw a x n + cond (x n) (a n) 0 + (sw a (fun k => y k && !x k) n + cond (y n && !x n) (a n) 0) =
      sw a y n + cond (y n) (a n) 0 + (sw a (fun k => x k && !y k) n + cond (x n && !y n) (a n) 0)
    generalize sw a x n = A at ih ⊢
    generalize sw a y n = B at ih ⊢
    generalize sw a (fun k => y k && !x k) n = C at ih ⊢
    generalize sw a (fun k => x k && !y k) n = D at ih ⊢
    cases x n <;> cases y n
    · show A + 0 + (C + 0) = B + 0 + (D + 0); rw [Nat.add_zero, Nat.add_zero, Nat.add_zero, Nat.add_zero]; exact ih
    · show A + 0 + (C + a n) = B + a n + (D + 0)
      have e1 : A + 0 + (C + a n) = (A + C) + a n := by lib_nat
      have e2 : B + a n + (D + 0) = (B + D) + a n := by lib_nat
      rw [e1, e2, ih]
    · show A + a n + (C + 0) = B + 0 + (D + a n)
      have e1 : A + a n + (C + 0) = (A + C) + a n := by lib_nat
      have e2 : B + 0 + (D + a n) = (B + D) + a n := by lib_nat
      rw [e1, e2, ih]
    · show A + a n + (C + 0) = B + a n + (D + 0)
      have e1 : A + a n + (C + 0) = (A + C) + a n := by lib_nat
      have e2 : B + a n + (D + 0) = (B + D) + a n := by lib_nat
      rw [e1, e2, ih]

theorem sw_point (a : Nat → Nat) (u : Nat) : ∀ n, sw a (fun k => Nat.beq k u) n = cond (Nat.blt u n) (a u) 0
  | 0 => rfl
  | n + 1 => by
    have ih := sw_point a u n
    show sw a (fun k => Nat.beq k u) n + cond (Nat.beq n u) (a n) 0 = cond (Nat.blt u (n + 1)) (a u) 0
    rw [ih]
    match Nat.lt_or_ge u n with
    | .inl h =>
      have b1 : Nat.blt u n = true := Nat.ble_eq_true_of_le h
      have b2 : Nat.blt u (n + 1) = true := Nat.ble_eq_true_of_le (Nat.le_succ_of_le h)
      rw [b1, b2, beq_ne (fun e => Nat.lt_irrefl u (by rw [e] at h; exact h))]; rfl
    | .inr h => match Nat.decEq n u with
      | isTrue e =>
        have b1 : Nat.blt u n = false := match hb : Nat.blt u n with
          | true => absurd (Nat.le_of_ble_eq_true hb) (by rw [e]; exact Nat.not_succ_le_self u)
          | false => rfl
        have b2 : Nat.blt u (n + 1) = true := Nat.ble_eq_true_of_le (Nat.le_of_eq (congrArg (· + 1) e.symm))
        rw [b1, b2, e, beq_self _]; show 0 + a u = a u; exact Nat.zero_add _
      | isFalse e =>
        have hlt : n < u := match Nat.lt_or_ge n u with
          | .inl h' => h'
          | .inr h' => absurd (Nat.le_antisymm h h') e
        have b1 : Nat.blt u n = false := match hb : Nat.blt u n with
          | true => absurd (Nat.lt_trans hlt (Nat.le_of_ble_eq_true hb)) (Nat.lt_irrefl n)
          | false => rfl
        have b2 : Nat.blt u (n + 1) = false := match hb : Nat.blt u (n + 1) with
          | true => absurd (Nat.lt_of_lt_of_le hlt (Nat.le_of_succ_le_succ (Nat.le_of_ble_eq_true hb))) (Nat.lt_irrefl n)
          | false => rfl
        rw [b1, b2, beq_ne e]; rfl

/-- **a swap changes the weighted sum by a_u − a_t.** -/
theorem sw_swap (a : Nat → Nat) (x : Nat → Bool) (t u n : Nat) (ht : x t = true) (hu : x u = false) (htu : t ≠ u)
    (htn : t < n) (hun : u < n) : sw a (swp x t u) n + a t = sw a x n + a u := by
  have d := sw_diff a x (swp x t u) n
  have p1 : sw a (fun k => swp x t u k && !x k) n = sw a (fun k => Nat.beq k u) n :=
    sw_congr a _ _ n (fun k _ => by
      show (((x k && !(Nat.beq k t)) || Nat.beq k u) && !(x k)) = Nat.beq k u
      match Nat.decEq k u with
      | isTrue e => rw [e, beq_self _, hu]; rfl
      | isFalse e => rw [beq_ne e]; cases x k <;> cases Nat.beq k t <;> rfl)
  have p2 : sw a (fun k => x k && !swp x t u k) n = sw a (fun k => Nat.beq k t) n :=
    sw_congr a _ _ n (fun k _ => by
      show (x k && !((x k && !(Nat.beq k t)) || Nat.beq k u)) = Nat.beq k t
      match Nat.decEq k t with
      | isTrue e => rw [e, beq_self _, ht, beq_ne htu]; rfl
      | isFalse e =>
        rw [beq_ne e]
        cases x k
        · rfl
        · show (!(true || Nat.beq k u)) = false; rfl)
  have bt : Nat.blt t n = true := Nat.ble_eq_true_of_le htn
  have bu : Nat.blt u n = true := Nat.ble_eq_true_of_le hun
  rw [p1, p2, sw_point, sw_point, bt, bu] at d
  exact d.symm

theorem md2_cancel {A B c d : Nat} (hA : md 2 A = 0) (hB : md 2 B = 0) (h : A + c = B + d) : md 2 c = md 2 d := by
  have e1 : md 2 c = md 2 (A + c) := by
    rw [← md_add_l (by decide : 0 < 2) A c, hA, Nat.zero_add]
  have e2 : md 2 d = md 2 (B + d) := by
    rw [← md_add_l (by decide : 0 < 2) B d, hB, Nat.zero_add]
  rw [e1, e2, h]

/-- the first q coordinates. -/
def I0 (q : Nat) (k : Nat) : Bool := Nat.blt k q

theorem sw_I0 (a : Nat → Nat) (q : Nat) : ∀ r, sw a (I0 q) (q + r) = sw a (fun _ => true) q := by
  have lo : ∀ m, m ≤ q → sw a (I0 q) m = sw a (fun _ => true) m := fun m hm =>
    sw_congr a _ _ m (fun k hk => Nat.ble_eq_true_of_le (Nat.le_trans hk hm))
  intro r
  induction r with
  | zero => exact lo q (Nat.le_refl q)
  | succ r ih =>
    show sw a (I0 q) (q + r) + cond (Nat.blt (q + r) q) (a (q + r)) 0 = sw a (fun _ => true) q
    have b : Nat.blt (q + r) q = false := match hb : Nat.blt (q + r) q with
      | true => absurd (Nat.le_trans (Nat.succ_le_succ (Nat.le_add_right q r)) (Nat.le_of_ble_eq_true hb)) (Nat.not_succ_le_self q)
      | false => rfl
    rw [b, ih]; rfl

theorem sw_ones : ∀ m, sw (fun _ => 1) (fun _ => true) m = m
  | 0 => rfl
  | m + 1 => by
    show sw (fun _ => 1) (fun _ => true) m + 1 = m + 1
    rw [sw_ones m]

theorem sw_eqc (a : Nat → Nat) (r q : Nat) (h : ∀ k, k < q → md 2 (a k) = r) :
    ∀ m, m ≤ q → md 2 (sw a (fun _ => true) m) = md 2 (m * r)
  | 0, _ => congrArg (md 2) (Nat.zero_mul r).symm
  | m + 1, hm => by
    show md 2 (sw a (fun _ => true) m + a m) = md 2 ((m + 1) * r)
    rw [md_add (by decide : 0 < 2), sw_eqc a r q h m (Nat.le_of_succ_le hm), h m hm, md_add_l (by decide : 0 < 2)]
    have e : (m + 1) * r = m * r + r := by lib_nat
    rw [e]

/-- **An affine F_2 form vanishing on all weight-q inputs (q odd, q < n) has only even coefficients.** -/
theorem lin_zero (a : Nat → Nat) (q n : Nat) (hq : md 2 q = 1) (hn : q < n)
    (hz : ∀ x : Nat → Bool, sw (fun _ => 1) x n = q → md 2 (sw a x n) = 0) : ∀ k, k < n → md 2 (a k) = 0 := by
  obtain ⟨r0, hr0⟩ := Nat.le.dest (Nat.le_of_lt hn)
  have w0 : sw (fun _ => 1) (I0 q) n = q := by rw [← hr0, sw_I0, sw_ones]
  have z0 : md 2 (sw a (I0 q) n) = 0 := hz _ w0
  have q0 : 0 < q := match q, hq with
    | 0, h => absurd h (by decide)
    | k + 1, _ => Nat.zero_lt_succ k
  have eq_tu : ∀ t u, t < q → q ≤ u → u < n → md 2 (a t) = md 2 (a u) := by
    intro t u ht hu hun
    have xt : I0 q t = true := Nat.ble_eq_true_of_le ht
    have xu : I0 q u = false := match hb : Nat.blt u q with
      | true => absurd (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true hb) hu) (Nat.lt_irrefl u)
      | false => hb
    have htu : t ≠ u := fun e => Nat.lt_irrefl q (Nat.lt_of_le_of_lt hu (e ▸ ht))
    have htn : t < n := Nat.lt_trans ht hn
    have ww := sw_swap (fun _ => 1) (I0 q) t u n xt xu htu htn hun
    rw [w0] at ww
    have w1 : sw (fun _ => 1) (swp (I0 q) t u) n = q := Nat.succ.inj ww
    exact md2_cancel (hz _ w1) z0 (sw_swap a (I0 q) t u n xt xu htu htn hun)
  have all : ∀ k, k < n → md 2 (a k) = md 2 (a q) := by
    intro k hk
    match Nat.lt_or_ge k q with
    | .inl h => exact eq_tu k q h (Nat.le_refl q) hn
    | .inr h => exact (eq_tu 0 k q0 h hk).symm.trans (eq_tu 0 q q0 (Nat.le_refl q) hn)
  have s1 : md 2 (sw a (I0 q) n) = md 2 (q * md 2 (a q)) := by
    rw [← hr0, sw_I0]
    exact sw_eqc a (md 2 (a q)) q (fun k hk => all k (Nat.lt_trans hk hn)) q (Nat.le_refl q)
  have s2 : md 2 (q * md 2 (a q)) = md 2 (a q) := by
    have e : ∀ R, q * R = R + 2 * (dv 2 q * R) := by
      intro R
      have sq := spec 2 q
      rw [hq] at sq
      generalize dv 2 q = H at sq ⊢
      rw [sq]; lib_nat
    rw [e, md_add_mul (by decide : 0 < 2), md_md (by decide : 0 < 2)]
  intro k hk
  rw [all k hk, ← s2, ← s1, z0]

end LibAccMod2Affine

#print axioms LibAccMod2Affine.sw_congr
#print axioms LibAccMod2Affine.beq_ne
#print axioms LibAccMod2Affine.sw_diff
#print axioms LibAccMod2Affine.sw_point
#print axioms LibAccMod2Affine.sw_swap
#print axioms LibAccMod2Affine.md2_cancel
#print axioms LibAccMod2Affine.sw_I0
#print axioms LibAccMod2Affine.sw_ones
#print axioms LibAccMod2Affine.sw_eqc
#print axioms LibAccMod2Affine.lin_zero
