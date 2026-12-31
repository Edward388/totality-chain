/-
  lib/acc/AccMagGapWindow.lean — T46 shared library, P vs NP cell 5' (S5, GoodW; work/PNP_MAG.md 2026-12-20 15:02): does the
  range of c where MMW magnification works overlap the range where the local upper bound of gap-MCSP has oracle fan-in
  outside the locality-barrier definition (fan-in N^{o(1)})?
  MMW19 Thm 1.1 (checked against the PDF, PNP_MAG 10:13): MCSP[s] (s = 2^{n/c}) is computed by size Õ(N·s²) circuits with
  Σ3SAT gates of input length ℓ = Õ(s²); if NP ⊆ ACC0 then Σ3SAT of length ℓ has ACC0 size ℓ^k, so MCSP[s] gets ACC0 size
  S with S^c ≤ N^{c+2+2k} (logs dropped). Magnification at threshold N^{1+a/b} needs S^b ≤ N^{b+a}.
  Local upper bound (AccMcspGapLocal/GapParams): fan-in F = Õ(s) = N^{1/c}, i.e. F^c ≤ N.
    window_iff     the magnification condition b·(c+2+2k) ≤ c·(b+a) is equivalent to b·(2+2k) ≤ a·c, which is exactly the
                   fan-in condition F^{b(2+2k)} ≤ N^a (fan-in at most N^{ε/(2+2k)}): the two ranges are the same set of c
    mag_size       b·(2+2k) ≤ a·c, S^c ≤ N^{c+2+2k} ⇒ S^b ≤ N^{b+a}
    fan_size       b·(2+2k) ≤ a·c, F^c ≤ N, F ≥ 1 ⇒ F^{b(2+2k)} ≤ N^a
    window_nonempty  c0 = b·(2+2k) is in the window whenever a ≥ 1
    pos_exp        in the window the fan-in exponent 1/c is positive (fan-in ≥ 2 forces F^c ≥ 2^c > 1): N^{o(1)} is reached only
                   as c → ∞, so for every fixed c in the window the bound is outside the barrier's definition
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Semi

namespace LibAccMagGapWindow

theorem pw_add (x : Nat) (a : Nat) : ∀ b, x ^ (a + b) = x ^ a * x ^ b
  | 0 => (Nat.mul_one _).symm
  | b + 1 => by
    show x ^ (a + b) * x = x ^ a * (x ^ b * x)
    rw [pw_add x a b]; generalize x ^ a = p; generalize x ^ b = q; lib_nat

theorem pw_mul (x a : Nat) : ∀ b, (x ^ a) ^ b = x ^ (a * b)
  | 0 => rfl
  | b + 1 => by
    show (x ^ a) ^ b * x ^ a = x ^ (a * (b + 1))
    have e : a * (b + 1) = a * b + a := by lib_nat
    rw [pw_mul x a b, e, pw_add]

theorem one_le_pw {x : Nat} (hx : 1 ≤ x) : ∀ d, 1 ≤ x ^ d
  | 0 => Nat.le_refl 1
  | d + 1 => Nat.mul_le_mul (one_le_pw hx d) hx

theorem cancel_l : ∀ t x y : Nat, t + x = t + y → x = y
  | 0, x, y, h => (Nat.zero_add x).symm.trans (h.trans (Nat.zero_add y))
  | t + 1, x, y, h => by
    have e1 : t + 1 + x = (t + x) + 1 := by lib_nat
    have e2 : t + 1 + y = (t + y) + 1 := by lib_nat
    rw [e1, e2] at h
    exact cancel_l t x y (Nat.succ.inj h)

theorem le_cancel_l (t x y : Nat) (h : t + x ≤ t + y) : x ≤ y :=
  match Nat.le.dest h with
  | ⟨d, hd⟩ => Nat.le.intro (cancel_l t (x + d) y ((by lib_nat : t + (x + d) = t + x + d).trans hd))

theorem pw_le_exp {x : Nat} (hx : 1 ≤ x) {e1 e2 : Nat} (h : e1 ≤ e2) : x ^ e1 ≤ x ^ e2 := by
  match Nat.le.dest h with
  | ⟨d, hd⟩ =>
    rw [← hd, pw_add]
    have : 1 ≤ x ^ d := one_le_pw hx d
    exact Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ this)

theorem pw_le_base {x y : Nat} (h : x ≤ y) : ∀ m, x ^ m ≤ y ^ m
  | 0 => Nat.le_refl 1
  | m + 1 => Nat.mul_le_mul (pw_le_base h m) h

/-- x^c ≤ y^c with c ≥ 1 ⇒ x ≤ y. -/
theorem root_le {x y c : Nat} (hc : 1 ≤ c) (h : x ^ c ≤ y ^ c) : x ≤ y := by
  cases Nat.lt_or_ge y x with
  | inr hle => exact hle
  | inl hlt =>
    exfalso
    have key : ∀ m, y ^ (m + 1) < x ^ (m + 1) := by
      intro m; induction m with
      | zero => show 1 * y < 1 * x; rw [Nat.one_mul, Nat.one_mul]; exact hlt
      | succ m ih =>
        show y ^ (m + 1) * y < x ^ (m + 1) * x
        exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt hlt))
          (by
            have hx : 0 < x := Nat.lt_of_le_of_lt (Nat.zero_le y) hlt
            have e1 : y ^ (m + 1) * x + x ≤ x ^ (m + 1) * x := by
              have : (y ^ (m + 1) + 1) * x ≤ x ^ (m + 1) * x := Nat.mul_le_mul_right x ih
              have e : (y ^ (m + 1) + 1) * x = y ^ (m + 1) * x + x := by generalize y ^ (m + 1) = t; lib_nat
              rw [e] at this; exact this
            exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hx) e1)
    match Nat.le.dest hc with
    | ⟨d, hd⟩ =>
      have e : c = d + 1 := (Nat.add_comm 1 d).symm.trans hd |>.symm
      rw [e] at h
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (key d) h)

/-- **The two ranges coincide.** -/
theorem window_iff (a b k c : Nat) : b * (c + 2 + 2 * k) ≤ c * (b + a) ↔ b * (2 + 2 * k) ≤ a * c := by
  have e1 : b * (c + 2 + 2 * k) = b * c + b * (2 + 2 * k) := by lib_nat
  have e2 : c * (b + a) = b * c + a * c := by lib_nat
  rw [e1, e2]
  exact ⟨fun h => le_cancel_l _ _ _ h, fun h => Nat.add_le_add_left h _⟩

/-- **Magnified size below N^{1+a/b} in the window.** -/
theorem mag_size (a b k c N S : Nat) (hc : 1 ≤ c) (hN : 1 ≤ N) (hw : b * (2 + 2 * k) ≤ a * c)
    (hS : S ^ c ≤ N ^ (c + 2 + 2 * k)) : S ^ b ≤ N ^ (b + a) := by
  apply root_le hc
  have h1 : (S ^ b) ^ c = (S ^ c) ^ b := by rw [pw_mul, pw_mul, Nat.mul_comm]
  have h2 : (N ^ (b + a)) ^ c = N ^ (c * (b + a)) := by rw [pw_mul, Nat.mul_comm]
  rw [h1, h2]
  refine Nat.le_trans (pw_le_base hS b) ?_
  rw [pw_mul]
  apply pw_le_exp hN
  have := (window_iff a b k c).2 hw
  rw [Nat.mul_comm]; exact this

/-- **Fan-in below N^{a/(b(2+2k))} in the window.** -/
theorem fan_size (a b k c N F : Nat) (hF : 1 ≤ F) (hw : b * (2 + 2 * k) ≤ a * c) (hFN : F ^ c ≤ N) :
    F ^ (b * (2 + 2 * k)) ≤ N ^ a := by
  refine Nat.le_trans (pw_le_exp hF hw) ?_
  have : F ^ (a * c) = (F ^ c) ^ a := by rw [pw_mul, Nat.mul_comm]
  rw [this]; exact pw_le_base hFN a

theorem window_nonempty (a b k : Nat) (ha : 1 ≤ a) : b * (2 + 2 * k) ≤ a * (b * (2 + 2 * k)) :=
  Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul_right _ ha)

/-- **For each fixed c the fan-in is a positive power of N**: F ≥ 2 and F^c ≤ N give 2^c ≤ N, so F is not below N^δ for
δ < 1/c (outside the N^{o(1)} definition at every fixed c). -/
theorem pos_exp (c N F : Nat) (hF : 2 ≤ F) (hFN : F ^ c ≤ N) : 2 ^ c ≤ N :=
  Nat.le_trans (pw_le_base hF c) hFN

end LibAccMagGapWindow

#print axioms LibAccMagGapWindow.pw_add
#print axioms LibAccMagGapWindow.pw_mul
#print axioms LibAccMagGapWindow.one_le_pw
#print axioms LibAccMagGapWindow.cancel_l
#print axioms LibAccMagGapWindow.le_cancel_l
#print axioms LibAccMagGapWindow.pw_le_exp
#print axioms LibAccMagGapWindow.pw_le_base
#print axioms LibAccMagGapWindow.root_le
#print axioms LibAccMagGapWindow.window_iff
#print axioms LibAccMagGapWindow.mag_size
#print axioms LibAccMagGapWindow.fan_size
#print axioms LibAccMagGapWindow.window_nonempty
#print axioms LibAccMagGapWindow.pos_exp
