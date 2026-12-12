/-
  hodge/APPair.lean — T41 cycle 268 (goal G8, general step): an arithmetic progression of step m/4 plus the pair
  (m/2 + 4a, m − 8a) is a balanced (Hodge) character of the Fermat variety, for every m = 4q.

  Lean 4 core plus lib/NatNorm (Nat polynomial identities), hodge/ModHand, hodge/GcdHand, hodge/HalfGeneral.
    mod_rep, mod_add, zero_mod_two    residues by hand (x = r + k m, r < m ⇒ x mod m = r; etc.)
    four_form, four_cases             t odd ⇒ t = 1 + 4s ∨ 3 + 4s;  N = n₀ + 4N′, n₀ < 4
    res_ap                            t(a + kq) mod 4q = ρ + q·e  when ta = ρ + q(n₀ + 4N′), n₀ + k t₀ = e + 4f
    tsum_key                          for odd t with ρ = ta mod q ∉ {0, q/2}:
                                      Σ ⟨t c_i⟩ = 12q = 3m  for c = [a, a+q, a+2q, a+3q, 2q+4a, b], 8a + b = 4q
    ap_pair_bal                       c is balanced in m = 4q whenever every unit t has ρ_t ∉ {0, q/2}
    ap_pair_96, ap_pair_104           the AP(24), AP(26) characters of Unreached96 come from ap_pair_bal
-/
import lib.NatNorm
import hodge.GcdHand

namespace APPair
open Indecomp ModHand HalfGeneral

theorem mod_rep (x r m k : Nat) (hr : r < m) (h : x = r + k * m) : x % m = r := by
  rw [h, add_mul_mod' r m (Nat.lt_of_le_of_lt (Nat.zero_le r) hr) k]
  exact mod_lt' r m hr

theorem decomp (n m : Nat) (hm : 0 < m) : ∃ k, n = n % m + m * k :=
  GcdHand.div_mod m hm (n + 1) n (Nat.lt_succ_self n)

theorem mod_add (u v m : Nat) (hm : 0 < m) : (u % m + v % m) % m = (u + v) % m := by
  have ⟨i, hi⟩ := decomp u m hm
  have ⟨j, hj⟩ := decomp v m hm
  have e : u + v = (u % m + v % m) + (i + j) * m := by
    calc u + v = (u % m + m * i) + (v % m + m * j) := by rw [← hi, ← hj]
      _ = (u % m + v % m) + (i + j) * m := ((show (u % m) + (m)*(i) + ((v % m) + (m)*(j)) = (u % m) + (v % m) + ((i) + (j))*(m) from NatNorm.sound [u % m, v % m, m, i, j] (.add (.add (.var 0) (.mul (.var 2) (.var 3))) (.add (.var 1) (.mul (.var 2) (.var 4)))) (.add (.add (.var 0) (.var 1)) (.mul (.add (.var 3) (.var 4)) (.var 2))) rfl))
  rw [e, add_mul_mod' _ m hm]

theorem zero_mod_two (z m : Nat) (h0 : 0 < z) (h2 : z < m + m) (hz : z % m = 0) : z = m := by
  cases Nat.lt_or_ge z m with
  | inl h =>
    rw [mod_lt' z m h] at hz
    rw [hz] at h0
    exact absurd h0 (Nat.lt_irrefl 0)
  | inr h =>
    have ⟨w, hw⟩ := Nat.le.dest h
    have hwm : w < m := Nat.lt_of_add_lt_add_left (hw ▸ h2)
    have e : z % m = w := by
      rw [← hw, Nat.add_comm, add_mod' w m (Nat.lt_of_le_of_lt (Nat.zero_le w) hwm)]
      exact mod_lt' w m hwm
    rw [e] at hz
    rw [← hw, hz]
    exact Nat.add_zero m

theorem two_form : ∀ s, ∃ s', s = 2 * s' ∨ s = 2 * s' + 1
  | 0 => ⟨0, Or.inl rfl⟩
  | s + 1 => by
    have ⟨s', h⟩ := two_form s
    cases h with
    | inl h => exact ⟨s', Or.inr (by rw [h])⟩
    | inr h => exact ⟨s' + 1, Or.inl (by rw [h]; exact ((show 2*(s')+1+1 = 2*((s')+1) from NatNorm.sound [s'] (.add (.add (.mul (.lit 2) (.var 0)) (.lit 1)) (.lit 1)) (.mul (.lit 2) (.add (.var 0) (.lit 1))) rfl)))⟩

theorem four_form (t : Nat) (ht : isOdd t = true) : ∃ s, t = 1 + 4 * s ∨ t = 3 + 4 * s := by
  have ⟨s, hs⟩ := odd_form t ht
  have ⟨s', h⟩ := two_form s
  cases h with
  | inl h => exact ⟨s', Or.inl (by rw [hs, h]; exact ((show 2*(2*(s'))+1 = 1+4*(s') from NatNorm.sound [s'] (.add (.mul (.lit 2) (.mul (.lit 2) (.var 0))) (.lit 1)) (.add (.lit 1) (.mul (.lit 4) (.var 0))) rfl)))⟩
  | inr h => exact ⟨s', Or.inr (by rw [hs, h]; exact ((show 2*(2*(s')+1)+1 = 3+4*(s') from NatNorm.sound [s'] (.add (.mul (.lit 2) (.add (.mul (.lit 2) (.var 0)) (.lit 1))) (.lit 1)) (.add (.lit 3) (.mul (.lit 4) (.var 0))) rfl)))⟩

theorem four_cases : ∀ N, ∃ N', N = 0 + 4 * N' ∨ N = 1 + 4 * N' ∨ N = 2 + 4 * N' ∨ N = 3 + 4 * N'
  | 0 => ⟨0, Or.inl rfl⟩
  | N + 1 => by
    have ⟨N', h⟩ := four_cases N
    cases h with
    | inl h => exact ⟨N', Or.inr (Or.inl (by rw [h]; exact ((show 0+4*(N')+1 = 1+4*(N') from NatNorm.sound [N'] (.add (.add (.lit 0) (.mul (.lit 4) (.var 0))) (.lit 1)) (.add (.lit 1) (.mul (.lit 4) (.var 0))) rfl))))⟩
    | inr h => cases h with
      | inl h => exact ⟨N', Or.inr (Or.inr (Or.inl (by rw [h]; exact ((show 1+4*(N')+1 = 2+4*(N') from NatNorm.sound [N'] (.add (.add (.lit 1) (.mul (.lit 4) (.var 0))) (.lit 1)) (.add (.lit 2) (.mul (.lit 4) (.var 0))) rfl)))))⟩
      | inr h => cases h with
        | inl h => exact ⟨N', Or.inr (Or.inr (Or.inr (by rw [h]; exact ((show 2+4*(N')+1 = 3+4*(N') from NatNorm.sound [N'] (.add (.add (.lit 2) (.mul (.lit 4) (.var 0))) (.lit 1)) (.add (.lit 3) (.mul (.lit 4) (.var 0))) rfl)))))⟩
        | inr h => exact ⟨N' + 1, Or.inl (by rw [h]; exact ((show 3+4*(N')+1 = 0+4*((N')+1) from NatNorm.sound [N'] (.add (.add (.lit 3) (.mul (.lit 4) (.var 0))) (.lit 1)) (.add (.lit 0) (.mul (.lit 4) (.add (.var 0) (.lit 1)))) rfl)))⟩

theorem lt4 (ρ q e : Nat) (hρ : ρ < q) (he : e < 4) : ρ + q * e < 4 * q := by
  have ⟨d, hd⟩ := Nat.le.dest he
  have e1 : 4 * q = (q + q * e) + q * d := by
    rw [← hd]; exact ((show ((e)+1+(d))*(q) = (q) + (q)*(e) + (q)*(d) from NatNorm.sound [q, e, d] (.mul (.add (.add (.var 1) (.lit 1)) (.var 2)) (.var 0)) (.add (.add (.var 0) (.mul (.var 0) (.var 1))) (.mul (.var 0) (.var 2))) rfl))
  rw [e1]
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right hρ (q * e)) (Nat.le_add_right _ _)

theorem res_ap (q a t ρ N' s' t0 n0 k e f x : Nat) (hρ : ρ < q) (ht : t = t0 + 4 * s')
    (hta : t * a = ρ + q * (n0 + 4 * N')) (hx : x = a + k * q) (hk : n0 + k * t0 = e + 4 * f) (he : e < 4) :
    (t * x) % (4 * q) = ρ + q * e := by
  apply mod_rep _ _ _ (f + N' + k * s') (lt4 ρ q e hρ he)
  have e1 : t * x = t * a + k * q * t := by rw [hx]; exact ((show (t)*((a)+(k)*(q)) = (t)*(a) + (k)*(q)*(t) from NatNorm.sound [t, a, k, q] (.mul (.var 0) (.add (.var 1) (.mul (.var 2) (.var 3)))) (.add (.mul (.var 0) (.var 1)) (.mul (.mul (.var 2) (.var 3)) (.var 0))) rfl))
  rw [e1, hta, ht]
  have e2 : ρ + q * (n0 + 4 * N') + k * q * (t0 + 4 * s') = ρ + q * (n0 + k * t0) + (N' + k * s') * (4 * q) :=
    ((show (ρ) + (q)*((n0) + 4*(N')) + (k)*(q)*((t0) + 4*(s')) = (ρ) + (q)*((n0) + (k)*(t0)) + ((N') + (k)*(s'))*(4*(q)) from NatNorm.sound [ρ, q, n0, N', k, t0, s'] (.add (.add (.var 0) (.mul (.var 1) (.add (.var 2) (.mul (.lit 4) (.var 3))))) (.mul (.mul (.var 4) (.var 1)) (.add (.var 5) (.mul (.lit 4) (.var 6))))) (.add (.add (.var 0) (.mul (.var 1) (.add (.var 2) (.mul (.var 4) (.var 5))))) (.mul (.add (.var 3) (.mul (.var 4) (.var 6))) (.mul (.lit 4) (.var 1)))) rfl))
  rw [e2, hk]
  exact ((show (ρ) + (q)*((e) + 4*(f)) + ((N') + (k)*(s'))*(4*(q)) = (ρ) + (q)*(e) + ((f) + (N') + (k)*(s'))*(4*(q)) from NatNorm.sound [ρ, q, e, f, N', k, s'] (.add (.add (.var 0) (.mul (.var 1) (.add (.var 2) (.mul (.lit 4) (.var 3))))) (.mul (.add (.var 4) (.mul (.var 5) (.var 6))) (.mul (.lit 4) (.var 1)))) (.add (.add (.var 0) (.mul (.var 1) (.var 2))) (.mul (.add (.add (.var 3) (.var 4)) (.mul (.var 5) (.var 6))) (.mul (.lit 4) (.var 1)))) rfl))

/-- The four AP residues sum to 4ρ + 6q (for given residue pattern e₀..e₃). -/
theorem ap4 (q a t ρ N' s' t0 n0 e0 e1 e2 e3 f0 f1 f2 f3 : Nat) (hρ : ρ < q) (ht : t = t0 + 4 * s')
    (hta : t * a = ρ + q * (n0 + 4 * N'))
    (k0 : n0 + 0 * t0 = e0 + 4 * f0) (k1 : n0 + 1 * t0 = e1 + 4 * f1) (k2 : n0 + 2 * t0 = e2 + 4 * f2)
    (k3 : n0 + 3 * t0 = e3 + 4 * f3) (l0 : e0 < 4) (l1 : e1 < 4) (l2 : e2 < 4) (l3 : e3 < 4)
    (h6 : e0 + e1 + e2 + e3 = 6) :
    (t * a) % (4 * q) + ((t * (a + q)) % (4 * q) + ((t * (a + 2 * q)) % (4 * q) + (t * (a + 3 * q)) % (4 * q)))
      = 4 * ρ + 6 * q := by
  rw [res_ap q a t ρ N' s' t0 n0 0 e0 f0 a hρ ht hta ((show (a) = (a) + 0*(q) from NatNorm.sound [a, q] (.var 0) (.add (.var 0) (.mul (.lit 0) (.var 1))) rfl)) k0 l0,
    res_ap q a t ρ N' s' t0 n0 1 e1 f1 (a + q) hρ ht hta ((show (a)+(q) = (a) + 1*(q) from NatNorm.sound [a, q] (.add (.var 0) (.var 1)) (.add (.var 0) (.mul (.lit 1) (.var 1))) rfl)) k1 l1,
    res_ap q a t ρ N' s' t0 n0 2 e2 f2 (a + 2 * q) hρ ht hta rfl k2 l2,
    res_ap q a t ρ N' s' t0 n0 3 e3 f3 (a + 3 * q) hρ ht hta rfl k3 l3]
  have e : ρ + q * e0 + (ρ + q * e1 + (ρ + q * e2 + (ρ + q * e3))) = 4 * ρ + q * (e0 + e1 + e2 + e3) :=
    ((show (ρ) + (q)*(e0) + ((ρ) + (q)*(e1) + ((ρ) + (q)*(e2) + ((ρ) + (q)*(e3)))) = 4*(ρ) + (q)*((e0) + (e1) + (e2) + (e3)) from NatNorm.sound [ρ, q, e0, e1, e2, e3] (.add (.add (.var 0) (.mul (.var 1) (.var 2))) (.add (.add (.var 0) (.mul (.var 1) (.var 3))) (.add (.add (.var 0) (.mul (.var 1) (.var 4))) (.add (.var 0) (.mul (.var 1) (.var 5)))))) (.add (.mul (.lit 4) (.var 0)) (.mul (.var 1) (.add (.add (.add (.var 2) (.var 3)) (.var 4)) (.var 5)))) rfl))
  rw [e, h6, Nat.mul_comm q 6]

theorem add_lt_add' (a b c d : Nat) (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  Nat.lt_trans (Nat.add_lt_add_right h1 c) (Nat.add_lt_add_left h2 b)

theorem pos4 (q : Nat) (hq : 0 < q) : 0 < 4 * q :=
  Nat.lt_of_lt_of_le hq (by rw [((show 4*(q) = (q) + 3*(q) from NatNorm.sound [q] (.mul (.lit 4) (.var 0)) (.add (.var 0) (.mul (.lit 3) (.var 0))) rfl))]; exact Nat.le_add_right q (3 * q))

theorem res_p1A (q a t ρ N' s' t0 n0 g : Nat) (ht : t = t0 + 4 * s') (hta : t * a = ρ + q * (n0 + 4 * N'))
    (hg : 2 * t0 = 2 + 4 * g) (hA : 4 * ρ + 2 * q < 4 * q) : (t * (2 * q + 4 * a)) % (4 * q) = 4 * ρ + 2 * q := by
  apply mod_rep _ _ _ (g + 2 * s' + n0 + 4 * N') hA
  rw [((show (t)*(2*(q)+4*(a)) = 2*(q)*(t) + 4*((t)*(a)) from NatNorm.sound [t, q, a] (.mul (.var 0) (.add (.mul (.lit 2) (.var 1)) (.mul (.lit 4) (.var 2)))) (.add (.mul (.mul (.lit 2) (.var 1)) (.var 0)) (.mul (.lit 4) (.mul (.var 0) (.var 2)))) rfl)), hta, ht,
    ((show 2*(q)*((t0)+4*(s')) + 4*((ρ) + (q)*((n0)+4*(N'))) = (q)*(2*(t0)) + 4*(ρ) + (2*(s') + (n0) + 4*(N'))*(4*(q)) from NatNorm.sound [q, t0, ρ, s', n0, N'] (.add (.mul (.mul (.lit 2) (.var 0)) (.add (.var 1) (.mul (.lit 4) (.var 3)))) (.mul (.lit 4) (.add (.var 2) (.mul (.var 0) (.add (.var 4) (.mul (.lit 4) (.var 5))))))) (.add (.add (.mul (.var 0) (.mul (.lit 2) (.var 1))) (.mul (.lit 4) (.var 2))) (.mul (.add (.add (.mul (.lit 2) (.var 3)) (.var 4)) (.mul (.lit 4) (.var 5))) (.mul (.lit 4) (.var 0)))) rfl)), hg]
  exact ((show (q)*(2+4*(g)) + 4*(ρ) + (2*(s') + (n0) + 4*(N'))*(4*(q)) = 4*(ρ) + 2*(q) + ((g) + 2*(s') + (n0) + 4*(N'))*(4*(q)) from NatNorm.sound [q, g, ρ, s', n0, N'] (.add (.add (.mul (.var 0) (.add (.lit 2) (.mul (.lit 4) (.var 1)))) (.mul (.lit 4) (.var 2))) (.mul (.add (.add (.mul (.lit 2) (.var 3)) (.var 4)) (.mul (.lit 4) (.var 5))) (.mul (.lit 4) (.var 0)))) (.add (.add (.mul (.lit 4) (.var 2)) (.mul (.lit 2) (.var 0))) (.mul (.add (.add (.add (.var 1) (.mul (.lit 2) (.var 3))) (.var 4)) (.mul (.lit 4) (.var 5))) (.mul (.lit 4) (.var 0)))) rfl))

theorem res_p1B (q a t ρ N' s' t0 n0 g w : Nat) (ht : t = t0 + 4 * s') (hta : t * a = ρ + q * (n0 + 4 * N'))
    (hg : 2 * t0 = 2 + 4 * g) (hw : 4 * ρ = 2 * q + w) (hwl : w < 4 * q) : (t * (2 * q + 4 * a)) % (4 * q) = w := by
  apply mod_rep _ _ _ (1 + g + 2 * s' + n0 + 4 * N') hwl
  rw [((show (t)*(2*(q)+4*(a)) = 2*(q)*(t) + 4*((t)*(a)) from NatNorm.sound [t, q, a] (.mul (.var 0) (.add (.mul (.lit 2) (.var 1)) (.mul (.lit 4) (.var 2)))) (.add (.mul (.mul (.lit 2) (.var 1)) (.var 0)) (.mul (.lit 4) (.mul (.var 0) (.var 2)))) rfl)), hta, ht,
    ((show 2*(q)*((t0)+4*(s')) + 4*((ρ) + (q)*((n0)+4*(N'))) = (q)*(2*(t0)) + 4*(ρ) + (2*(s') + (n0) + 4*(N'))*(4*(q)) from NatNorm.sound [q, t0, ρ, s', n0, N'] (.add (.mul (.mul (.lit 2) (.var 0)) (.add (.var 1) (.mul (.lit 4) (.var 3)))) (.mul (.lit 4) (.add (.var 2) (.mul (.var 0) (.add (.var 4) (.mul (.lit 4) (.var 5))))))) (.add (.add (.mul (.var 0) (.mul (.lit 2) (.var 1))) (.mul (.lit 4) (.var 2))) (.mul (.add (.add (.mul (.lit 2) (.var 3)) (.var 4)) (.mul (.lit 4) (.var 5))) (.mul (.lit 4) (.var 0)))) rfl)), hg, hw]
  exact ((show (q)*(2+4*(g)) + (2*(q) + (w)) + (2*(s') + (n0) + 4*(N'))*(4*(q)) = (w) + (1 + (g) + 2*(s') + (n0) + 4*(N'))*(4*(q)) from NatNorm.sound [q, g, w, s', n0, N'] (.add (.add (.mul (.var 0) (.add (.lit 2) (.mul (.lit 4) (.var 1)))) (.add (.mul (.lit 2) (.var 0)) (.var 2))) (.mul (.add (.add (.mul (.lit 2) (.var 3)) (.var 4)) (.mul (.lit 4) (.var 5))) (.mul (.lit 4) (.var 0)))) (.add (.var 2) (.mul (.add (.add (.add (.add (.lit 1) (.var 1)) (.mul (.lit 2) (.var 3))) (.var 4)) (.mul (.lit 4) (.var 5))) (.mul (.lit 4) (.var 0)))) rfl))

theorem res_8A (q a t ρ N' n0 : Nat) (hta : t * a = ρ + q * (n0 + 4 * N')) (h8 : 8 * ρ < 4 * q) :
    (t * (8 * a)) % (4 * q) = 8 * ρ := by
  apply mod_rep _ _ _ (2 * n0 + 8 * N') h8
  rw [((show (t)*(8*(a)) = 8*((t)*(a)) from NatNorm.sound [t, a] (.mul (.var 0) (.mul (.lit 8) (.var 1))) (.mul (.lit 8) (.mul (.var 0) (.var 1))) rfl)), hta]
  exact ((show 8*((ρ) + (q)*((n0) + 4*(N'))) = 8*(ρ) + (2*(n0) + 8*(N'))*(4*(q)) from NatNorm.sound [ρ, q, n0, N'] (.mul (.lit 8) (.add (.var 0) (.mul (.var 1) (.add (.var 2) (.mul (.lit 4) (.var 3)))))) (.add (.mul (.lit 8) (.var 0)) (.mul (.add (.mul (.lit 2) (.var 2)) (.mul (.lit 8) (.var 3))) (.mul (.lit 4) (.var 1)))) rfl))

theorem res_8B (q a t ρ N' n0 w : Nat) (hta : t * a = ρ + q * (n0 + 4 * N')) (hw : 4 * ρ = 2 * q + w)
    (h8 : w + w < 4 * q) : (t * (8 * a)) % (4 * q) = w + w := by
  apply mod_rep _ _ _ (1 + 2 * n0 + 8 * N') h8
  rw [((show (t)*(8*(a)) = 8*((t)*(a)) from NatNorm.sound [t, a] (.mul (.var 0) (.mul (.lit 8) (.var 1))) (.mul (.lit 8) (.mul (.var 0) (.var 1))) rfl)), hta, ((show 8*((ρ) + (q)*((n0) + 4*(N'))) = 2*(4*(ρ)) + (2*(n0) + 8*(N'))*(4*(q)) from NatNorm.sound [ρ, q, n0, N'] (.mul (.lit 8) (.add (.var 0) (.mul (.var 1) (.add (.var 2) (.mul (.lit 4) (.var 3)))))) (.add (.mul (.lit 2) (.mul (.lit 4) (.var 0))) (.mul (.add (.mul (.lit 2) (.var 2)) (.mul (.lit 8) (.var 3))) (.mul (.lit 4) (.var 1)))) rfl)), hw]
  exact ((show 2*(2*(q) + (w)) + (2*(n0) + 8*(N'))*(4*(q)) = (w) + (w) + (1 + 2*(n0) + 8*(N'))*(4*(q)) from NatNorm.sound [q, w, n0, N'] (.add (.mul (.lit 2) (.add (.mul (.lit 2) (.var 0)) (.var 1))) (.mul (.add (.mul (.lit 2) (.var 2)) (.mul (.lit 8) (.var 3))) (.mul (.lit 4) (.var 0)))) (.add (.add (.var 1) (.var 1)) (.mul (.add (.add (.lit 1) (.mul (.lit 2) (.var 2))) (.mul (.lit 8) (.var 3))) (.mul (.lit 4) (.var 0)))) rfl))

theorem comp (x y m r : Nat) (hm : 0 < m) (hy : y % m = r) (hr0 : 0 < r) (hrm : r < m) (hxy : (x + y) % m = 0) :
    x % m + r = m := by
  have e := mod_add x y m hm
  rw [hy, hxy] at e
  exact zero_mod_two _ m (Nat.lt_of_lt_of_le hr0 (Nat.le_add_left r _)) (add_lt_add' _ _ _ _ (Nat.mod_lt x hm) hrm) e

theorem tb8 (q a b t : Nat) (hq : 0 < q) (hb : 8 * a + b = 4 * q) : (t * b + t * (8 * a)) % (4 * q) = 0 := by
  rw [((show (t)*(b) + (t)*(8*(a)) = (t)*(8*(a)+(b)) from NatNorm.sound [t, a, b] (.add (.mul (.var 0) (.var 2)) (.mul (.var 0) (.mul (.lit 8) (.var 1)))) (.mul (.var 0) (.add (.mul (.lit 8) (.var 1)) (.var 2))) rfl)), hb]
  exact mod_rep _ 0 _ t (pos4 q hq) ((show (t)*(4*(q)) = 0 + (t)*(4*(q)) from NatNorm.sound [t, q] (.mul (.var 0) (.mul (.lit 4) (.var 1))) (.add (.lit 0) (.mul (.var 0) (.mul (.lit 4) (.var 1)))) rfl))

theorem dbl_inj (x y : Nat) (h : x + x = y + y) : x = y := by
  cases Nat.lt_trichotomy x y with
  | inl l => exact absurd (h ▸ add_lt_add' _ _ _ _ l l) (Nat.lt_irrefl _)
  | inr h' => cases h' with
    | inl e => exact e
    | inr l => exact absurd (h ▸ add_lt_add' _ _ _ _ l l) (Nat.lt_irrefl _)

/-- **The pair part.** ⟨t(2q+4a)⟩ + ⟨tb⟩ + 4ρ = 6q. -/
theorem pair_sum (q a b t ρ N' s' t0 n0 g : Nat) (hq : 0 < q) (hb : 8 * a + b = 4 * q) (hρq : ρ < q) (hρ0 : 0 < ρ)
    (hρh : ρ + ρ ≠ q) (ht : t = t0 + 4 * s') (hta : t * a = ρ + q * (n0 + 4 * N')) (hg : 2 * t0 = 2 + 4 * g) :
    (t * (2 * q + 4 * a)) % (4 * q) + (t * b) % (4 * q) + 4 * ρ = 6 * q := by
  have hm := pos4 q hq
  have h4 : 4 * ρ < 4 * q := by
    rw [((show 4*(ρ) = (ρ) + (ρ) + ((ρ) + (ρ)) from NatNorm.sound [ρ] (.mul (.lit 4) (.var 0)) (.add (.add (.var 0) (.var 0)) (.add (.var 0) (.var 0))) rfl)), ((show 4*(q) = (q) + (q) + ((q) + (q)) from NatNorm.sound [q] (.mul (.lit 4) (.var 0)) (.add (.add (.var 0) (.var 0)) (.add (.var 0) (.var 0))) rfl))]
    exact add_lt_add' _ _ _ _ (add_lt_add' _ _ _ _ hρq hρq) (add_lt_add' _ _ _ _ hρq hρq)
  cases Nat.lt_trichotomy (4 * ρ) (2 * q) with
  | inl lt =>
    have hA : 4 * ρ + 2 * q < 4 * q := by
      rw [((show 4*(q) = 2*(q) + 2*(q) from NatNorm.sound [q] (.mul (.lit 4) (.var 0)) (.add (.mul (.lit 2) (.var 0)) (.mul (.lit 2) (.var 0))) rfl))]; exact Nat.add_lt_add_right lt (2 * q)
    have h8 : 8 * ρ < 4 * q := by
      rw [((show 8*(ρ) = 4*(ρ) + 4*(ρ) from NatNorm.sound [ρ] (.mul (.lit 8) (.var 0)) (.add (.mul (.lit 4) (.var 0)) (.mul (.lit 4) (.var 0))) rfl)), ((show 4*(q) = 2*(q) + 2*(q) from NatNorm.sound [q] (.mul (.lit 4) (.var 0)) (.add (.mul (.lit 2) (.var 0)) (.mul (.lit 2) (.var 0))) rfl))]; exact add_lt_add' _ _ _ _ lt lt
    have h80 : 0 < 8 * ρ := Nat.lt_of_lt_of_le hρ0 (by rw [((show 8*(ρ) = (ρ) + 7*(ρ) from NatNorm.sound [ρ] (.mul (.lit 8) (.var 0)) (.add (.var 0) (.mul (.lit 7) (.var 0))) rfl))]; exact Nat.le_add_right _ _)
    have hB := comp (t * b) (t * (8 * a)) (4 * q) (8 * ρ) hm (res_8A q a t ρ N' n0 hta h8) h80 h8 (tb8 q a b t hq hb)
    rw [res_p1A q a t ρ N' s' t0 n0 g ht hta hg hA,
      ((show 4*(ρ) + 2*(q) + ((t * b) % (4 * q)) + 4*(ρ) = 2*(q) + (((t * b) % (4 * q)) + 8*(ρ)) from NatNorm.sound [ρ, q, (t * b) % (4 * q)] (.add (.add (.add (.mul (.lit 4) (.var 0)) (.mul (.lit 2) (.var 1))) (.var 2)) (.mul (.lit 4) (.var 0))) (.add (.mul (.lit 2) (.var 1)) (.add (.var 2) (.mul (.lit 8) (.var 0)))) rfl)), hB]
    exact ((show 2*(q) + 4*(q) = 6*(q) from NatNorm.sound [q] (.add (.mul (.lit 2) (.var 0)) (.mul (.lit 4) (.var 0))) (.mul (.lit 6) (.var 0)) rfl))
  | inr h => cases h with
    | inl eq =>
      have e2 : ρ + ρ = q := dbl_inj _ _ (by rw [((show (ρ) + (ρ) + ((ρ) + (ρ)) = 4*(ρ) from NatNorm.sound [ρ] (.add (.add (.var 0) (.var 0)) (.add (.var 0) (.var 0))) (.mul (.lit 4) (.var 0)) rfl)), eq]; exact ((show 2*(q) = (q) + (q) from NatNorm.sound [q] (.mul (.lit 2) (.var 0)) (.add (.var 0) (.var 0)) rfl)))
      exact absurd e2 hρh
    | inr gt =>
      have ⟨k, hk⟩ := Nat.le.dest gt
      have hw : 4 * ρ = 2 * q + (k + 1) := by rw [← hk]; exact ((show 2*(q) + 1 + (k) = 2*(q) + ((k) + 1) from NatNorm.sound [q, k] (.add (.add (.mul (.lit 2) (.var 0)) (.lit 1)) (.var 1)) (.add (.mul (.lit 2) (.var 0)) (.add (.var 1) (.lit 1))) rfl))
      have hw2 : k + 1 < 2 * q := by
        apply Nat.lt_of_add_lt_add_left (n := 2 * q)
        rw [← hw, ← ((show 4*(q) = 2*(q) + 2*(q) from NatNorm.sound [q] (.mul (.lit 4) (.var 0)) (.add (.mul (.lit 2) (.var 0)) (.mul (.lit 2) (.var 0))) rfl))]; exact h4
      have h2q : 0 < 2 * q := Nat.lt_of_lt_of_le hq (by rw [((show 2*(q) = (q) + (q) from NatNorm.sound [q] (.mul (.lit 2) (.var 0)) (.add (.var 0) (.var 0)) rfl))]; exact Nat.le_add_right q q)
      have hwl : k + 1 < 4 * q := Nat.lt_trans hw2 (by rw [((show 4*(q) = 2*(q) + 2*(q) from NatNorm.sound [q] (.mul (.lit 4) (.var 0)) (.add (.mul (.lit 2) (.var 0)) (.mul (.lit 2) (.var 0))) rfl))]; exact Nat.lt_add_of_pos_right h2q)
      have h8 : (k + 1) + (k + 1) < 4 * q := by rw [((show 4*(q) = 2*(q) + 2*(q) from NatNorm.sound [q] (.mul (.lit 4) (.var 0)) (.add (.mul (.lit 2) (.var 0)) (.mul (.lit 2) (.var 0))) rfl))]; exact add_lt_add' _ _ _ _ hw2 hw2
      have hB := comp (t * b) (t * (8 * a)) (4 * q) ((k + 1) + (k + 1)) hm (res_8B q a t ρ N' n0 (k + 1) hta hw h8)
        (Nat.lt_of_lt_of_le (Nat.succ_pos k) (Nat.le_add_right _ _)) h8 (tb8 q a b t hq hb)
      rw [res_p1B q a t ρ N' s' t0 n0 g (k + 1) ht hta hg hw hwl, hw,
        ((show ((k + 1)) + ((t * b) % (4 * q)) + (2*(q) + ((k + 1))) = 2*(q) + (((t * b) % (4 * q)) + (((k + 1)) + ((k + 1)))) from NatNorm.sound [(k + 1), q, (t * b) % (4 * q)] (.add (.add (.var 0) (.var 2)) (.add (.mul (.lit 2) (.var 1)) (.var 0))) (.add (.mul (.lit 2) (.var 1)) (.add (.var 2) (.add (.var 0) (.var 0)))) rfl)), hB]
      exact ((show 2*(q) + 4*(q) = 6*(q) from NatNorm.sound [q] (.add (.mul (.lit 2) (.var 0)) (.mul (.lit 4) (.var 0))) (.mul (.lit 6) (.var 0)) rfl))

theorem combine (X P B ρ q : Nat) (h1 : X = 4 * ρ + 6 * q) (h2 : P + B + 4 * ρ = 6 * q) : X + (P + B) = 12 * q := by
  rw [h1, ((show 4*(ρ) + 6*(q) + ((P) + (B)) = 6*(q) + ((P) + (B) + 4*(ρ)) from NatNorm.sound [ρ, q, P, B] (.add (.add (.mul (.lit 4) (.var 0)) (.mul (.lit 6) (.var 1))) (.add (.var 2) (.var 3))) (.add (.mul (.lit 6) (.var 1)) (.add (.add (.var 2) (.var 3)) (.mul (.lit 4) (.var 0)))) rfl)), h2]
  exact ((show 6*(q) + 6*(q) = 12*(q) from NatNorm.sound [q] (.add (.mul (.lit 6) (.var 0)) (.mul (.lit 6) (.var 0))) (.mul (.lit 12) (.var 0)) rfl))

/-- **Key identity.** For odd t with ρ = ⟨ta⟩_q ∉ {0, q/2}: Σ ⟨t c_i⟩_m = 12q = 3m. -/
theorem tsum_key (q a b t ρ N : Nat) (hq : 0 < q) (hb : 8 * a + b = 4 * q) (ht : isOdd t = true)
    (hN : t * a = ρ + q * N) (hρq : ρ < q) (hρ0 : 0 < ρ) (hρh : ρ + ρ ≠ q) :
    tsum (4 * q) t [a, a + q, a + 2 * q, a + 3 * q, 2 * q + 4 * a, b] = 12 * q := by
  show (t * a) % (4 * q) + ((t * (a + q)) % (4 * q) + ((t * (a + 2 * q)) % (4 * q) + ((t * (a + 3 * q)) % (4 * q) + ((t * (2 * q + 4 * a)) % (4 * q) + ((t * b) % (4 * q) + 0))))) = 12 * q
  rw [((show ((t * a) % (4 * q)) + (((t * (a + q)) % (4 * q)) + (((t * (a + 2 * q)) % (4 * q)) + (((t * (a + 3 * q)) % (4 * q)) + (((t * (2 * q + 4 * a)) % (4 * q)) + (((t * b) % (4 * q)) + 0))))) = ((t * a) % (4 * q)) + (((t * (a + q)) % (4 * q)) + (((t * (a + 2 * q)) % (4 * q)) + ((t * (a + 3 * q)) % (4 * q)))) + (((t * (2 * q + 4 * a)) % (4 * q)) + ((t * b) % (4 * q))) from NatNorm.sound [(t * a) % (4 * q), (t * (a + q)) % (4 * q), (t * (a + 2 * q)) % (4 * q), (t * (a + 3 * q)) % (4 * q), (t * (2 * q + 4 * a)) % (4 * q), (t * b) % (4 * q)] (.add (.var 0) (.add (.var 1) (.add (.var 2) (.add (.var 3) (.add (.var 4) (.add (.var 5) (.lit 0))))))) (.add (.add (.var 0) (.add (.var 1) (.add (.var 2) (.var 3)))) (.add (.var 4) (.var 5))) rfl))]
  have ⟨s', hs⟩ := four_form t ht
  have ⟨N', hN'⟩ := four_cases N
  cases hs with
  | inl hs =>
    cases hN' with
    | inl hn =>
      have hta : t * a = ρ + q * (0 + 4 * N') := by rw [hN, hn]
      exact combine _ _ _ ρ q (ap4 q a t ρ N' s' 1 0 0 1 2 3 0 0 0 0 hρq hs hta rfl rfl rfl rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl)
        (pair_sum q a b t ρ N' s' 1 0 0 hq hb hρq hρ0 hρh hs hta rfl)
    | inr hn => cases hn with
      | inl hn =>
        have hta : t * a = ρ + q * (1 + 4 * N') := by rw [hN, hn]
        exact combine _ _ _ ρ q (ap4 q a t ρ N' s' 1 1 1 2 3 0 0 0 0 1 hρq hs hta rfl rfl rfl rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl)
          (pair_sum q a b t ρ N' s' 1 1 0 hq hb hρq hρ0 hρh hs hta rfl)
      | inr hn => cases hn with
        | inl hn =>
          have hta : t * a = ρ + q * (2 + 4 * N') := by rw [hN, hn]
          exact combine _ _ _ ρ q (ap4 q a t ρ N' s' 1 2 2 3 0 1 0 0 1 1 hρq hs hta rfl rfl rfl rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl)
            (pair_sum q a b t ρ N' s' 1 2 0 hq hb hρq hρ0 hρh hs hta rfl)
        | inr hn =>
          have hta : t * a = ρ + q * (3 + 4 * N') := by rw [hN, hn]
          exact combine _ _ _ ρ q (ap4 q a t ρ N' s' 1 3 3 0 1 2 0 1 1 1 hρq hs hta rfl rfl rfl rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl)
            (pair_sum q a b t ρ N' s' 1 3 0 hq hb hρq hρ0 hρh hs hta rfl)
  | inr hs =>
    cases hN' with
    | inl hn =>
      have hta : t * a = ρ + q * (0 + 4 * N') := by rw [hN, hn]
      exact combine _ _ _ ρ q (ap4 q a t ρ N' s' 3 0 0 3 2 1 0 0 1 2 hρq hs hta rfl rfl rfl rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl)
        (pair_sum q a b t ρ N' s' 3 0 1 hq hb hρq hρ0 hρh hs hta rfl)
    | inr hn => cases hn with
      | inl hn =>
        have hta : t * a = ρ + q * (1 + 4 * N') := by rw [hN, hn]
        exact combine _ _ _ ρ q (ap4 q a t ρ N' s' 3 1 1 0 3 2 0 1 1 2 hρq hs hta rfl rfl rfl rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl)
          (pair_sum q a b t ρ N' s' 3 1 1 hq hb hρq hρ0 hρh hs hta rfl)
      | inr hn => cases hn with
        | inl hn =>
          have hta : t * a = ρ + q * (2 + 4 * N') := by rw [hN, hn]
          exact combine _ _ _ ρ q (ap4 q a t ρ N' s' 3 2 2 1 0 3 0 1 2 2 hρq hs hta rfl rfl rfl rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl)
            (pair_sum q a b t ρ N' s' 3 2 1 hq hb hρq hρ0 hρh hs hta rfl)
        | inr hn =>
          have hta : t * a = ρ + q * (3 + 4 * N') := by rw [hN, hn]
          exact combine _ _ _ ρ q (ap4 q a t ρ N' s' 3 3 3 2 1 0 0 1 2 3 hρq hs hta rfl rfl rfl rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl)
            (pair_sum q a b t ρ N' s' 3 3 1 hq hb hρq hρ0 hρh hs hta rfl)

def good (q a t : Nat) : Bool := !(Nat.beq ((t * a) % q) 0) && !(Nat.beq ((t * a) % q + (t * a) % q) q)

theorem all_and {α : Type} (p r : α → Bool) : ∀ l : List α, l.all p = true → l.all r = true →
    l.all (fun x => p x && r x) = true
  | [], _, _ => rfl
  | x :: l, h1, h2 => by
    have h1' : (p x && l.all p) = true := h1
    have h2' : (r x && l.all r) = true := h2
    cases a : p x <;> cases b : r x <;> rw [a] at h1' <;> rw [b] at h2'
    · exact Bool.noConfusion h1'
    · exact Bool.noConfusion h1'
    · exact Bool.noConfusion h2'
    · show ((p x && r x) && l.all _) = true
      rw [a, b, all_and p r l h1' h2']; rfl

theorem bool_ne {b : Bool} (h : (!b) = true) : b = false := by
  cases b with
  | false => rfl
  | true => exact Bool.noConfusion h

/-- **AP(m/4) + pair is balanced.** For m = 4q, 8a + b = 4q and every unit t with ⟨ta⟩_q ∉ {0, q/2}, the character
    [a, a+q, a+2q, a+3q, 2q+4a, b] is balanced (Hodge). -/
theorem ap_pair_bal (q a b : Nat) (hq : 0 < q) (hb : 8 * a + b = 4 * q)
    (hgood : (FermatPrime.units (4 * q)).all (good q a) = true) :
    bal (4 * q) [a, a + q, a + 2 * q, a + 3 * q, 2 * q + 4 * a, b] = true := by
  have hodd : (FermatPrime.units (4 * q)).all isOdd = true := by
    rw [((show 4*(q) = 2*(q) + 2*(q) from NatNorm.sound [q] (.mul (.lit 4) (.var 0)) (.add (.mul (.lit 2) (.var 0)) (.mul (.lit 2) (.var 0))) rfl))]; exact GcdHand.units_odd (2 * q)
  unfold bal
  apply all_imp _ _ _ _ (all_and _ _ _ hodd hgood)
  intro t h
  have h' : (isOdd t && good q a t) = true := h
  cases ho : isOdd t with
  | false => rw [ho] at h'; exact Bool.noConfusion h'
  | true =>
    rw [ho] at h'
    have hg : (!(Nat.beq ((t * a) % q) 0) && !(Nat.beq ((t * a) % q + (t * a) % q) q)) = true := h'
    cases g1 : Nat.beq ((t * a) % q) 0 <;> cases g2 : Nat.beq ((t * a) % q + (t * a) % q) q <;>
      rw [g1, g2] at hg
    · have ⟨N, hN⟩ := decomp (t * a) q hq
      have e := tsum_key q a b t _ N hq hb ho hN (Nat.mod_lt _ hq)
        (Nat.pos_of_ne_zero (Nat.ne_of_beq_eq_false g1)) (Nat.ne_of_beq_eq_false g2)
      rw [e]
      show Nat.beq (12 * q + 12 * q) (6 * (4 * q)) = true
      rw [((show 6*(4*(q)) = 12*(q) + 12*(q) from NatNorm.sound [q] (.mul (.lit 6) (.mul (.lit 4) (.var 0))) (.add (.mul (.lit 12) (.var 0)) (.mul (.lit 12) (.var 0))) rfl))]
      exact beq_self _
    · exact Bool.noConfusion hg
    · exact Bool.noConfusion hg
    · exact Bool.noConfusion hg

/-- The AP(24) + pair characters at m = 96 with a = 1, 2, 3 (orbit representatives in Unreached96). -/
theorem ap_pair_96 : bal 96 [1, 25, 49, 73, 52, 88] = true ∧ bal 96 [2, 26, 50, 74, 56, 80] = true
    ∧ bal 96 [3, 27, 51, 75, 60, 72] = true :=
  ⟨ap_pair_bal 24 1 88 (Nat.le_of_ble_eq_true rfl) rfl rfl, ap_pair_bal 24 2 80 (Nat.le_of_ble_eq_true rfl) rfl rfl,
   ap_pair_bal 24 3 72 (Nat.le_of_ble_eq_true rfl) rfl rfl⟩

/-- The AP(26) + pair character at m = 104 (Unreached96.reps104). -/
theorem ap_pair_104 : bal 104 [1, 27, 53, 79, 56, 96] = true :=
  ap_pair_bal 26 1 96 (Nat.le_of_ble_eq_true rfl) rfl rfl

/-- The hypothesis holds for a = 1 and every 3 ≤ q ≤ 40 (m = 12 … 160). -/
theorem good1_table : (List.range 38).all (fun i => (FermatPrime.units (4 * (i + 3))).all (good (i + 3) 1)) = true := rfl

end APPair

#print axioms APPair.mod_rep
#print axioms APPair.mod_add
#print axioms APPair.zero_mod_two
#print axioms APPair.four_form
#print axioms APPair.four_cases
#print axioms APPair.res_ap
#print axioms APPair.ap4
#print axioms APPair.pair_sum
#print axioms APPair.tsum_key
#print axioms APPair.ap_pair_bal
#print axioms APPair.ap_pair_96
#print axioms APPair.ap_pair_104
#print axioms APPair.good1_table
