/-
  ym/TuranWin — T45, G51 (Wilson weight log-concave at every truncation), binomial part.
  For N = r + s:  (r+1)C(N,r+1) = s·C(N,r)  and  (s+1)C(N,r−1) = r·C(N,r)  (absorb), hence
      (r+1)(s+1)·(C(N,r−1) + C(N,r+1)) = C(N,r)·(r(r+1) + s(s+1)),
  so the end pair 2C(N,r) − C(N,r−1) − C(N,r+1) of a symmetric window has the sign of r + s + 2 − (r − s)²
  (end_pos, end_neg); and C(N,k) ≤ C(N,k+1) below the centre (mono_half). Lean 4 core only, no axioms.
-/
import ym.TuranCoef

namespace TuranWin

open LibBinom TuranCoef

/-- (r+1) C(r+s, r+1) = s C(r+s, r) -/
theorem up (r s : Nat) : C (r + s) (r + 1) * (r + 1) = C (r + s) r * s := by
  have h := absorb (r + s) r
  apply add_cancel _ _ (C (r + s) r * r)
  rw [h]; lib_nat

/-- (s+1) C(r+1+s, r) = (r+1) C(r+1+s, r+1) -/
theorem down (r s : Nat) : C (r + 1 + s) r * (s + 1) = C (r + 1 + s) (r + 1) * (r + 1) := by
  have h := absorb (r + 1 + s) r
  apply add_cancel _ _ (C (r + 1 + s) r * r)
  rw [show C (r + 1 + s) r * (s + 1) + C (r + 1 + s) r * r = C (r + 1 + s) r * (r + 1 + s) by lib_nat, ← h]

/-- below the centre the binomial coefficients increase: C(k+1+k+e, k) ≤ C(k+1+k+e, k+1) -/
theorem mono_half (k e : Nat) : C (k + (k + 1 + e)) k ≤ C (k + (k + 1 + e)) (k + 1) := by
  have h := up k (k + 1 + e)
  have le : C (k + (k + 1 + e)) k * (k + 1) ≤ C (k + (k + 1 + e)) (k + 1) * (k + 1) := by
    rw [h]; exact LibNatLe.le_of_eq_add (show C (k + (k + 1 + e)) k * (k + 1 + e) = C (k + (k + 1 + e)) k * (k + 1) + C (k + (k + 1 + e)) k * e by lib_nat)
  exact mul_le_cancel k _ _ le

/-- the end-pair identity, N = (r+1) + (s+1), centre value c = C(N, r+1):
    (r+2)(s+2)(C(N,r) + C(N,r+2)) = c((r+1)(r+2) + (s+1)(s+2)) -/
theorem pair_id (r s : Nat) :
    (r + 2) * (s + 2) * (C (r + 1 + (s + 1)) r + C (r + 1 + (s + 1)) (r + 1 + 1))
      = C (r + 1 + (s + 1)) (r + 1) * ((r + 1) * (r + 2) + (s + 1) * (s + 2)) := by
  have hu := up (r + 1) (s + 1)
  have hd := down r (s + 1)
  have e : (r + 2) * (s + 2) * (C (r + 1 + (s + 1)) r + C (r + 1 + (s + 1)) (r + 1 + 1))
      = (r + 2) * (C (r + 1 + (s + 1)) r * (s + 1 + 1)) + (s + 2) * (C (r + 1 + (s + 1)) (r + 1 + 1) * (r + 1 + 1)) := by
    lib_nat
  rw [e, hd, hu]; lib_nat

/-- end pair ≥ 0 when (s−r)² ≤ r+s+4 (s = r + g): C(N,r) + C(N,r+2) ≤ 2 C(N,r+1), N = (r+1)+(s+1) -/
theorem end_pos (r g : Nat) (h : g * g ≤ r + (r + g) + 4) :
    C (r + 1 + (r + g + 1)) r + C (r + 1 + (r + g + 1)) (r + 1 + 1) ≤ 2 * C (r + 1 + (r + g + 1)) (r + 1) := by
  have hp := pair_id r (r + g)
  have ⟨t, ht⟩ := Nat.le.dest h
  let c := C (r + 1 + (r + g + 1)) (r + 1)
  let Q1 := (r + 1) * (r + 2) + (r + g + 1) * (r + g + 2)
  have hQ : 2 * ((r + 2) * (r + g + 2)) = Q1 + t := by
    apply add_cancel _ _ (g * g)
    rw [show Q1 + t + g * g = Q1 + (g * g + t) by lib_nat, ht]
    show 2 * ((r + 2) * (r + g + 2)) + g * g = (r + 1) * (r + 2) + (r + g + 1) * (r + g + 2) + (r + (r + g) + 4)
    lib_nat
  have le : (C (r + 1 + (r + g + 1)) r + C (r + 1 + (r + g + 1)) (r + 1 + 1)) * ((r + 1) * (r + g + 2) + (r + g + 1) + 1)
      ≤ 2 * C (r + 1 + (r + g + 1)) (r + 1) * ((r + 1) * (r + g + 2) + (r + g + 1) + 1) := by
    rw [show (C (r + 1 + (r + g + 1)) r + C (r + 1 + (r + g + 1)) (r + 1 + 1)) * ((r + 1) * (r + g + 2) + (r + g + 1) + 1)
        = (r + 2) * (r + g + 2) * (C (r + 1 + (r + g + 1)) r + C (r + 1 + (r + g + 1)) (r + 1 + 1)) by lib_nat, hp,
      show 2 * C (r + 1 + (r + g + 1)) (r + 1) * ((r + 1) * (r + g + 2) + (r + g + 1) + 1)
        = C (r + 1 + (r + g + 1)) (r + 1) * (2 * ((r + 2) * (r + g + 2))) by lib_nat, hQ]
    exact LibNatLe.le_of_eq_add (show c * (Q1 + t) = c * Q1 + c * t by lib_nat)
  exact mul_le_cancel _ _ _ le

theorem C_self : ∀ n, C n n = 1
  | 0 => rfl
  | n + 1 => by
    show C n n + C n (n + 1) = 1
    rw [C_self n, show n + 1 = n + 1 + 0 from rfl, C_gt n 0]

theorem succ_ne0 (x : Nat) (h : x + 1 = 0) : False := Nat.noConfusion h

/-- symmetry, by induction on n: a + b = n ⇒ C(n,a) = C(n,b) -/
theorem symmN (n : Nat) : ∀ a b, a + b = n → C n a = C n b := by
  induction n with
  | zero =>
    intro a b h
    cases a with
    | zero =>
      cases b with
      | zero => rfl
      | succ b => exact (succ_ne0 _ h).elim
    | succ a => exact (succ_ne0 (a + b) (by rw [show a + b + 1 = a + 1 + b by lib_nat]; exact h)).elim
  | succ n ih =>
    intro a b h
    cases a with
    | zero =>
      have hb : b = n + 1 := (Nat.zero_add b).symm.trans h
      rw [hb, C_zero_right, C_self]
    | succ a =>
      cases b with
      | zero =>
        have ha : a + 1 = n + 1 := h
        rw [ha, C_zero_right, C_self]
      | succ b =>
        have h' : a + 1 + b = n := Nat.succ.inj h
        have h1 := ih a (b + 1) (by rw [← h']; lib_nat)
        have h2 := ih (a + 1) b h'
        show C n a + C n (a + 1) = C n b + C n (b + 1)
        rw [h1, h2]; lib_nat

/-- symmetry: C(a+b, a) = C(a+b, b) -/
theorem symm (a b : Nat) : C (a + b) a = C (a + b) b := symmN (a + b) a b rfl

/-- window sum Σ_{i<len} h(a+i) -/
def ws (h : Nat → Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | a, len + 1 => h a + ws h (a + 1) len

theorem ws_ends (h : Nat → Nat) : ∀ len a, ws h a (len + 2) = h a + ws h (a + 1) len + h (a + len + 1)
  | 0, a => by show h a + (h (a + 1) + 0) = h a + 0 + h (a + 0 + 1); rw [Nat.add_zero a]; lib_nat
  | len + 1, a => by
    show h a + ws h (a + 1) (len + 2) = h a + (h (a + 1) + ws h (a + 1 + 1) len) + h (a + (len + 1) + 1)
    rw [ws_ends h len (a + 1), show a + 1 + len + 1 = a + (len + 1) + 1 by lib_nat]; lib_nat

theorem ws_congr (f g : Nat → Nat) : ∀ len a, (∀ i, f (a + i) = g (a + i)) → ws f a len = ws g a len
  | 0, _, _ => rfl
  | len + 1, a, h => by
    show f a + ws f (a + 1) len = g a + ws g (a + 1) len
    rw [show f a = g a from h 0, ws_congr f g len (a + 1) (fun i => by rw [show a + 1 + i = a + (i + 1) by lib_nat]; exact h (i + 1))]

theorem ws_add (f g : Nat → Nat) : ∀ len a, ws (fun j => f j + g j) a len = ws f a len + ws g a len
  | 0, _ => rfl
  | len + 1, a => by
    show f a + g a + ws (fun j => f j + g j) (a + 1) len = f a + ws f (a + 1) len + (g a + ws g (a + 1) len)
    rw [ws_add f g len (a + 1)]; lib_nat

theorem ws_snoc (h : Nat → Nat) : ∀ len a, ws h a (len + 1) = ws h a len + h (a + len)
  | 0, a => by show h a + 0 = 0 + h a; lib_nat
  | len + 1, a => by
    show h a + ws h (a + 1) (len + 1) = h a + ws h (a + 1) len + h (a + (len + 1))
    rw [ws_snoc h len (a + 1), show a + 1 + len = a + (len + 1) by lib_nat]; lib_nat

theorem ws_shift (h : Nat → Nat) : ∀ len a, ws h (a + 1) len = ws (fun i => h (i + 1)) a len
  | 0, _ => rfl
  | len + 1, a => by
    show h (a + 1) + ws h (a + 1 + 1) len = h (a + 1) + ws (fun i => h (i + 1)) (a + 1) len
    rw [ws_shift h len (a + 1)]

theorem ws_ext (f g : Nat → Nat) (h : ∀ j, f j = g j) : ∀ len a, ws f a len = ws g a len
  | 0, _ => rfl
  | len + 1, a => by
    show f a + ws f (a + 1) len = g a + ws g (a + 1) len
    rw [h a, ws_ext f g h len (a + 1)]

/-- Vandermonde in window form: Σ_{j ≤ m} C(m,j) C(M, t+j) = C(m+M, m+t) -/
theorem vand (M : Nat) : ∀ m t, ws (fun j => C m j * C M (t + j)) 0 (m + 1) = C (m + M) (m + t)
  | 0, t => by
    show C 0 0 * C M t + 0 = C (0 + M) (0 + t)
    rw [Nat.zero_add M, Nat.zero_add t]; show 1 * C M t + 0 = C M t; lib_nat
  | m + 1, t => by
    have A := vand M m (t + 1)
    have B := vand M m t
    have key : C m 0 * C M t + ws (fun i => C m (i + 1) * C M (t + (i + 1))) 0 (m + 1) = C (m + M) (m + t) := by
      have e1 := ws_snoc (fun j => C m j * C M (t + j)) (m + 1) 0
      have e0 : ws (fun j => C m j * C M (t + j)) 0 (m + 1 + 1)
          = C m 0 * C M (t + 0) + ws (fun j => C m j * C M (t + j)) (0 + 1) (m + 1) := rfl
      rw [e0, ws_shift, B, show 0 + (m + 1) = m + 1 + 0 by lib_nat, C_gt m 0] at e1
      have e2 : C m 0 * C M t + ws (fun i => C m (i + 1) * C M (t + (i + 1))) 0 (m + 1)
          = C (m + M) (m + t) + 0 * C M (t + (m + 1 + 0)) := e1
      rw [e2]; lib_nat
    show C (m + 1) 0 * C M (t + 0) + ws (fun j => C (m + 1) j * C M (t + j)) (0 + 1) (m + 1) = C (m + 1 + M) (m + 1 + t)
    rw [ws_shift, ws_ext (fun i => C (m + 1) (i + 1) * C M (t + (i + 1)))
      (fun i => C m i * C M (t + 1 + i) + C m (i + 1) * C M (t + (i + 1)))
      (fun i => by
        show (C m i + C m (i + 1)) * C M (t + (i + 1)) = C m i * C M (t + 1 + i) + C m (i + 1) * C M (t + (i + 1))
        rw [show t + (i + 1) = t + 1 + i by lib_nat]; lib_nat), ws_add, A]
    have k2 : C (m + 1) 0 * C M (t + 0) + ws (fun i => C m (i + 1) * C M (t + (i + 1))) 0 (m + 1) = C (m + M) (m + t) := by
      rw [C_zero_right]; rw [C_zero_right] at key; exact key
    rw [show C (m + 1) 0 * C M (t + 0) + (C (m + M) (m + (t + 1)) + ws (fun i => C m (i + 1) * C M (t + (i + 1))) 0 (m + 1))
        = C (m + M) (m + (t + 1)) + (C (m + 1) 0 * C M (t + 0) + ws (fun i => C m (i + 1) * C M (t + (i + 1))) 0 (m + 1)) by lib_nat,
      k2, show m + 1 + M = (m + M) + 1 by lib_nat, show m + 1 + t = (m + t) + 1 by lib_nat, pascal,
      show m + (t + 1) = (m + t) + 1 by lib_nat]
    lib_nat

theorem symm' (X Y Z : Nat) (h : Z = X + Y) : C Z X = C Z Y := by rw [h]; exact symm X Y

theorem mul_le_left (c : Nat) {x y : Nat} (h : x ≤ y) : c * x ≤ c * y := by
  have ⟨k, hk⟩ := Nat.le.dest h
  exact LibNatLe.le_of_eq_add (show c * y = c * x + c * k by rw [← hk]; lib_nat)

theorem sq_mono (x : Nat) : x * x ≤ (x + 2) * (x + 2) :=
  LibNatLe.le_of_eq_add (show (x + 2) * (x + 2) = x * x + (4 * x + 4) by lib_nat)

/-- end pair ≤ 0 when (s−r)² ≥ r+s+4 -/
theorem end_neg (r g : Nat) (h : r + (r + g) + 4 ≤ g * g) :
    2 * C (r + 1 + (r + g + 1)) (r + 1) ≤ C (r + 1 + (r + g + 1)) r + C (r + 1 + (r + g + 1)) (r + 1 + 1) := by
  have hp := pair_id r (r + g)
  have ⟨t, ht⟩ := Nat.le.dest h
  let c := C (r + 1 + (r + g + 1)) (r + 1)
  let Q1 := (r + 1) * (r + 2) + (r + g + 1) * (r + g + 2)
  have hQ : 2 * ((r + 2) * (r + g + 2)) + t = Q1 := by
    apply add_cancel _ _ (r + (r + g) + 4)
    rw [show 2 * ((r + 2) * (r + g + 2)) + t + (r + (r + g) + 4) = 2 * ((r + 2) * (r + g + 2)) + (r + (r + g) + 4 + t) by lib_nat, ht]
    show 2 * ((r + 2) * (r + g + 2)) + g * g = (r + 1) * (r + 2) + (r + g + 1) * (r + g + 2) + (r + (r + g) + 4)
    lib_nat
  have le : 2 * C (r + 1 + (r + g + 1)) (r + 1) * ((r + 1) * (r + g + 2) + (r + g + 1) + 1)
      ≤ (C (r + 1 + (r + g + 1)) r + C (r + 1 + (r + g + 1)) (r + 1 + 1)) * ((r + 1) * (r + g + 2) + (r + g + 1) + 1) := by
    rw [show (C (r + 1 + (r + g + 1)) r + C (r + 1 + (r + g + 1)) (r + 1 + 1)) * ((r + 1) * (r + g + 2) + (r + g + 1) + 1)
        = (r + 2) * (r + g + 2) * (C (r + 1 + (r + g + 1)) r + C (r + 1 + (r + g + 1)) (r + 1 + 1)) by lib_nat, hp,
      show 2 * C (r + 1 + (r + g + 1)) (r + 1) * ((r + 1) * (r + g + 2) + (r + g + 1) + 1)
        = C (r + 1 + (r + g + 1)) (r + 1) * (2 * ((r + 2) * (r + g + 2))) by lib_nat,
      show (r + 1) * (r + 2) + (r + g + 1) * (r + g + 2) = 2 * ((r + 2) * (r + g + 2)) + t from hQ.symm]
    exact LibNatLe.le_of_eq_add (show c * (2 * ((r + 2) * (r + g + 2)) + t) = c * (2 * ((r + 2) * (r + g + 2))) + c * t by lib_nat)
  exact mul_le_cancel _ _ _ le

/-- the two Turánian kernels at m: G_j = C(m,j)C(N,ν+j), F_j = C(m,j)C(N,ν+1+j), N = m+2ν+2 -/
def Gw (m ν j : Nat) : Nat := C m j * C (m + 2 * ν + 2) (ν + j)
def Fw (m ν j : Nat) : Nat := C m j * C (m + 2 * ν + 2) (ν + 1 + j)

theorem full (m ν : Nat) : ws (Gw m ν) 0 (m + 1) ≤ ws (Fw m ν) 0 (m + 1) := by
  have hG := vand (m + 2 * ν + 2) m ν
  have hF := vand (m + 2 * ν + 2) m (ν + 1)
  have eG : ws (Gw m ν) 0 (m + 1) = ws (fun j => C m j * C (m + 2 * ν + 2) (ν + j)) 0 (m + 1) := rfl
  have eF : ws (Fw m ν) 0 (m + 1) = ws (fun j => C m j * C (m + 2 * ν + 2) (ν + 1 + j)) 0 (m + 1) := rfl
  rw [eG, eF, hG, hF, show m + (m + 2 * ν + 2) = 2 * (m + ν) + 2 by lib_nat, show m + (ν + 1) = m + ν + 1 by lib_nat]
  exact central (m + ν)

/-- the end pair of the window [a, a+e+2] in m = a + (a+e+2) -/
theorem ends (m ν a e : Nat) (hm : m = a + (a + e + 2)) :
    Gw m ν a + Gw m ν (a + e + 2) = C m a * (C (m + 2 * ν + 2) (ν + a) + C (m + 2 * ν + 2) (ν + a + 2)) ∧
    Fw m ν a + Fw m ν (a + e + 2) = C m a * (2 * C (m + 2 * ν + 2) (ν + a + 1)) := by
  have s1 : C m (a + e + 2) = C m a := (symm' a (a + e + 2) m hm).symm
  have s2 : C (m + 2 * ν + 2) (ν + (a + e + 2)) = C (m + 2 * ν + 2) (ν + a + 2) :=
    symm' _ _ _ (by rw [hm]; lib_nat)
  have s3 : C (m + 2 * ν + 2) (ν + 1 + (a + e + 2)) = C (m + 2 * ν + 2) (ν + a + 1) :=
    symm' _ _ _ (by rw [hm]; lib_nat)
  constructor
  · show C m a * C (m + 2 * ν + 2) (ν + a) + C m (a + e + 2) * C (m + 2 * ν + 2) (ν + (a + e + 2)) = _
    rw [s1, s2]; lib_nat
  · show C m a * C (m + 2 * ν + 2) (ν + 1 + a) + C m (a + e + 2) * C (m + 2 * ν + 2) (ν + 1 + (a + e + 2)) = _
    rw [s1, s3, show ν + 1 + a = ν + a + 1 by lib_nat]; lib_nat

theorem pair_pos (m ν a e : Nat) (hm : m = a + (a + e + 2)) (h : (e + 2) * (e + 2) ≤ m + 2 * ν + 4) :
    Gw m ν a + Gw m ν (a + e + 2) ≤ Fw m ν a + Fw m ν (a + e + 2) := by
  rw [(ends m ν a e hm).1, (ends m ν a e hm).2]
  apply mul_le_left
  have := end_pos (ν + a) (e + 2) (by rw [hm] at h; rw [show ν + a + (ν + a + (e + 2)) + 4 = a + (a + e + 2) + 2 * ν + 4 by lib_nat]; exact h)
  rw [show ν + a + 1 + (ν + a + (e + 2) + 1) = m + 2 * ν + 2 by rw [hm]; lib_nat, show ν + a + 1 + 1 = ν + a + 2 by lib_nat] at this
  exact this

theorem pair_neg (m ν a e : Nat) (hm : m = a + (a + e + 2)) (h : m + 2 * ν + 4 ≤ (e + 2) * (e + 2)) :
    Fw m ν a + Fw m ν (a + e + 2) ≤ Gw m ν a + Gw m ν (a + e + 2) := by
  rw [(ends m ν a e hm).1, (ends m ν a e hm).2]
  apply mul_le_left
  have := end_neg (ν + a) (e + 2) (by rw [hm] at h; rw [show ν + a + (ν + a + (e + 2)) + 4 = a + (a + e + 2) + 2 * ν + 4 by lib_nat]; exact h)
  rw [show ν + a + 1 + (ν + a + (e + 2) + 1) = m + 2 * ν + 2 by rw [hm]; lib_nat, show ν + a + 1 + 1 = ν + a + 2 by lib_nat] at this
  exact this

theorem center0 (m ν a : Nat) (hm : m = a + a) : ws (Gw m ν) a 1 ≤ ws (Fw m ν) a 1 := by
  show C m a * C (m + 2 * ν + 2) (ν + a) + 0 ≤ C m a * C (m + 2 * ν + 2) (ν + 1 + a) + 0
  rw [Nat.add_zero, Nat.add_zero]
  apply mul_le_left
  have := central (ν + a)
  rw [show 2 * (ν + a) + 2 = m + 2 * ν + 2 by rw [hm]; lib_nat, show ν + a + 1 = ν + 1 + a by lib_nat] at this
  exact this

theorem center1 (m ν a : Nat) (hm : m = a + (a + 1)) : ws (Gw m ν) a 2 ≤ ws (Fw m ν) a 2 := by
  have s1 : C m (a + 1) = C m a := (symm' a (a + 1) m hm).symm
  have s2 : C (m + 2 * ν + 2) (ν + 1 + (a + 1)) = C (m + 2 * ν + 2) (ν + 1 + a) := symm' _ _ _ (by rw [hm]; lib_nat)
  show C m a * C (m + 2 * ν + 2) (ν + a) + (C m (a + 1) * C (m + 2 * ν + 2) (ν + (a + 1)) + 0)
    ≤ C m a * C (m + 2 * ν + 2) (ν + 1 + a) + (C m (a + 1) * C (m + 2 * ν + 2) (ν + 1 + (a + 1)) + 0)
  rw [s1, s2, show ν + (a + 1) = ν + 1 + a by lib_nat]
  have mh := mono_half (ν + a) 2
  rw [show ν + a + (ν + a + 1 + 2) = m + 2 * ν + 2 by rw [hm]; lib_nat, show ν + a + 1 = ν + 1 + a by lib_nat] at mh
  have ⟨k, hk⟩ := Nat.le.dest (mul_le_left (C m a) mh)
  exact LibNatLe.le_of_eq_add (show C m a * C (m + 2 * ν + 2) (ν + 1 + a) + (C m a * C (m + 2 * ν + 2) (ν + 1 + a) + 0)
    = C m a * C (m + 2 * ν + 2) (ν + a) + (C m a * C (m + 2 * ν + 2) (ν + 1 + a) + 0) + k by rw [← hk]; lib_nat)

theorem add_le_add' {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  have ⟨k1, e1⟩ := Nat.le.dest h1
  have ⟨k2, e2⟩ := Nat.le.dest h2
  exact LibNatLe.le_of_eq_add (show b + d = a + c + (k1 + k2) by rw [← e1, ← e2]; lib_nat)

theorem parity : ∀ e, ∃ k, e = 0 + 2 * k ∨ e = 1 + 2 * k
  | 0 => ⟨0, Or.inl rfl⟩
  | e + 1 => by
    have ⟨k, hk⟩ := parity e
    cases hk with
    | inl h => exact ⟨k, Or.inr (by rw [h]; lib_nat)⟩
    | inr h => exact ⟨k + 1, Or.inl (by rw [h]; lib_nat)⟩

/-- windows inside the positive region, built from the centre outwards -/
theorem chainA (m ν e0 : Nat) (he0 : e0 = 0 ∨ e0 = 1) : ∀ k a, a + (a + (e0 + 2 * k)) = m →
    (e0 + 2 * k) * (e0 + 2 * k) ≤ m + 2 * ν + 4 → ws (Gw m ν) a (e0 + 2 * k + 1) ≤ ws (Fw m ν) a (e0 + 2 * k + 1)
  | 0, a, hm, _ => by
    cases he0 with
    | inl h0 =>
      subst h0
      exact center0 m ν a (by rw [← hm]; try lib_nat)
    | inr h1 =>
      subst h1
      exact center1 m ν a (by rw [← hm]; try lib_nat)
  | k + 1, a, hm, hc => by
    have ih := chainA m ν e0 he0 k (a + 1) (by rw [← hm]; lib_nat)
      (Nat.le_trans (sq_mono (e0 + 2 * k)) (by rw [show e0 + 2 * k + 2 = e0 + 2 * (k + 1) by lib_nat]; exact hc))
    have hp := pair_pos m ν a (e0 + 2 * k) (by rw [← hm]; lib_nat)
      (by rw [show e0 + 2 * k + 2 = e0 + 2 * (k + 1) by lib_nat]; exact hc)
    rw [show e0 + 2 * (k + 1) + 1 = (e0 + 2 * k + 1) + 2 by lib_nat, ws_ends, ws_ends,
      show a + (e0 + 2 * k + 1) + 1 = a + (e0 + 2 * k) + 2 by lib_nat]
    have := add_le_add' hp ih
    exact (show Gw m ν a + ws (Gw m ν) (a + 1) (e0 + 2 * k + 1) + Gw m ν (a + (e0 + 2 * k) + 2)
        = Gw m ν a + Gw m ν (a + (e0 + 2 * k) + 2) + ws (Gw m ν) (a + 1) (e0 + 2 * k + 1) by lib_nat) ▸
      (show Fw m ν a + ws (Fw m ν) (a + 1) (e0 + 2 * k + 1) + Fw m ν (a + (e0 + 2 * k) + 2)
        = Fw m ν a + Fw m ν (a + (e0 + 2 * k) + 2) + ws (Fw m ν) (a + 1) (e0 + 2 * k + 1) by lib_nat) ▸ this

/-- windows in the negative region, peeled from the full window inwards -/
theorem chainB (m ν : Nat) : ∀ k e, k + (k + e) = m → m + 2 * ν + 4 ≤ (e + 2) * (e + 2) →
    ws (Gw m ν) k (e + 1) ≤ ws (Fw m ν) k (e + 1)
  | 0, e, hm, _ => by
    rw [show e = m by rw [← hm]; lib_nat]; exact full m ν
  | k + 1, e, hm, hc => by
    have ih := chainB m ν k (e + 2) (by rw [← hm]; lib_nat) (Nat.le_trans hc (sq_mono (e + 2)))
    have hn := pair_neg m ν k e (by rw [← hm]; lib_nat) hc
    rw [show e + 2 + 1 = (e + 1) + 2 by lib_nat, ws_ends, ws_ends, show k + (e + 1) + 1 = k + e + 2 by lib_nat] at ih
    have h2 : Gw m ν k + Gw m ν (k + e + 2) + ws (Gw m ν) (k + 1) (e + 1)
        ≤ Gw m ν k + Gw m ν (k + e + 2) + ws (Fw m ν) (k + 1) (e + 1) := by
      have h3 : Gw m ν k + Gw m ν (k + e + 2) + ws (Gw m ν) (k + 1) (e + 1)
          ≤ Fw m ν k + Fw m ν (k + e + 2) + ws (Fw m ν) (k + 1) (e + 1) :=
        (show Gw m ν k + ws (Gw m ν) (k + 1) (e + 1) + Gw m ν (k + e + 2)
          = Gw m ν k + Gw m ν (k + e + 2) + ws (Gw m ν) (k + 1) (e + 1) by lib_nat) ▸
        (show Fw m ν k + ws (Fw m ν) (k + 1) (e + 1) + Fw m ν (k + e + 2)
          = Fw m ν k + Fw m ν (k + e + 2) + ws (Fw m ν) (k + 1) (e + 1) by lib_nat) ▸ ih
      exact Nat.le_trans h3 (add_le_add' hn (Nat.le_refl _))
    have h4 := add_le_cancel (ws (Gw m ν) (k + 1) (e + 1)) (ws (Fw m ν) (k + 1) (e + 1)) (Gw m ν k + Gw m ν (k + e + 2))
      (by rw [Nat.add_comm (ws (Gw m ν) (k + 1) (e + 1)), Nat.add_comm (ws (Fw m ν) (k + 1) (e + 1))]; exact h2)
    exact h4

/-- **Turán on every symmetric window**: Σ_{j=a}^{m−a} C(m,j)C(N,ν+j) ≤ Σ_{j=a}^{m−a} C(m,j)C(N,ν+1+j), N = m+2ν+2 -/
theorem win (m ν a e : Nat) (hm : a + (a + e) = m) : ws (Gw m ν) a (e + 1) ≤ ws (Fw m ν) a (e + 1) := by
  cases Nat.le_total ((e + 2) * (e + 2)) (m + 2 * ν + 4) with
  | inl h =>
    have ⟨k, hk⟩ := parity e
    cases hk with
    | inl h0 =>
      rw [h0] at hm h ⊢
      exact chainA m ν 0 (Or.inl rfl) k a hm (Nat.le_trans (sq_mono _) h)
    | inr h1 =>
      rw [h1] at hm h ⊢
      exact chainA m ν 1 (Or.inr rfl) k a hm (Nat.le_trans (sq_mono _) h)
  | inr h => exact chainB m ν a e hm h

end TuranWin

#print axioms TuranWin.up
#print axioms TuranWin.down
#print axioms TuranWin.mono_half
#print axioms TuranWin.pair_id
#print axioms TuranWin.end_pos
#print axioms TuranWin.end_neg
#print axioms TuranWin.C_self
#print axioms TuranWin.symmN
#print axioms TuranWin.symm
#print axioms TuranWin.ws_ends
#print axioms TuranWin.vand
#print axioms TuranWin.full
#print axioms TuranWin.ends
#print axioms TuranWin.pair_pos
#print axioms TuranWin.pair_neg
#print axioms TuranWin.center0
#print axioms TuranWin.center1
#print axioms TuranWin.parity
#print axioms TuranWin.chainA
#print axioms TuranWin.chainB
#print axioms TuranWin.win
#print axioms TuranWin.succ_ne0
#print axioms TuranWin.ws_congr
#print axioms TuranWin.ws_add
#print axioms TuranWin.ws_snoc
#print axioms TuranWin.ws_shift
#print axioms TuranWin.ws_ext
#print axioms TuranWin.symm'
#print axioms TuranWin.mul_le_left
#print axioms TuranWin.sq_mono
#print axioms TuranWin.add_le_add'
