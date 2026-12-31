/-
  lib/SU2VerlindeTrunc.lean — T46 shared library: the truncated case of the SU(2) level-k Verlinde read-off.
  q^(2k+4) = 1, q q' = 1; s_a(j) = (q^j)^(a+1) − (q'^j)^(a+1) (lib/SU2SMatrix).
    s_k1          s_(k+1)(j) = 0
    s_refl        l + i = k  ->  s_(k+2+i)(j) = − s_l(j)                   (reflection of S-matrix rows)
    T_k1, T_refl  T(c, k+1) = 0,  T(c, k+2+i) = − T(c, l)
    point_trunc   domain: s_c s_0 chi_(a+s+1) chi_(a+s+1+m)(t_j) = s_c s_0 cgS a m (t_j)  when m + 2a + 2 + s = k + 1
    verlinde_trunc, verlinde_trunc_zero   the S-matrix reads off the truncated fusion coefficients
                  N_(a+s+1, a+s+1+m)^c = 1 for c = m + 2 i0 (i0 ≤ a), 0 otherwise (c ≤ k)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SU2VerlindeGen
import lib.SU2Level

namespace LibSU2VerlindeTrunc
open DetChain LibRing LibCharOrth LibSU2SMatrix LibSU2VerlindeInv LibSU2VerlindeGen

variable {R : Type} (K : CRing R)

theorem xy_one (q q' : R) (hq : K.mul q q' = K.one) (j n : Nat) : K.mul (pw K (pw K q j) n) (pw K (pw K q' j) n) = K.one := by
  rw [← mul_pw, ← mul_pw, hq, pw_one', pw_one']

theorem x_top (q : R) (k : Nat) (hN : pw K q (k + k + 4) = K.one) (j : Nat) : pw K (pw K q j) (k + k + 4) = K.one := by
  rw [pw_swap, hN, pw_one']

/-- **s_(k+1)(j) = 0.** -/
theorem s_k1 (q q' : R) (hq : K.mul q q' = K.one) (k : Nat) (hN : pw K q (k + k + 4) = K.one) (j : Nat) :
    sv K q q' (k + 1) j = K.zero := by
  have hXY := xy_one K q q' hq j (k + 2)
  have hXX : K.mul (pw K (pw K q j) (k + 2)) (pw K (pw K q j) (k + 2)) = K.one := by
    rw [← pw_add, show k + 2 + (k + 2) = k + k + 4 by lib_nat, x_top K q k hN j]
  show K.add (pw K (pw K q j) (k + 1 + 1)) (K.neg (pw K (pw K q' j) (k + 1 + 1))) = K.zero
  generalize pw K (pw K q j) (k + 1 + 1) = X at hXY hXX ⊢
  generalize pw K (pw K q' j) (k + 1 + 1) = Y at hXY hXX ⊢
  have e : K.add X (K.neg Y) = K.add (K.mul X (K.mul X Y)) (K.neg (K.mul Y (K.mul X X))) := by
    rw [hXY, hXX]; lib_ring
  rw [e]; lib_ring

/-- **Reflection: l + i = k implies s_(k+2+i)(j) = − s_l(j).** -/
theorem s_refl (q q' : R) (hq : K.mul q q' = K.one) (k : Nat) (hN : pw K q (k + k + 4) = K.one) (l i : Nat) (h : l + i = k) (j : Nat) :
    sv K q q' (k + 2 + i) j = K.neg (sv K q q' l j) := by
  have hBD := xy_one K q q' hq j (l + 1)
  have hAB : K.mul (pw K (pw K q j) (k + 2 + i + 1)) (pw K (pw K q j) (l + 1)) = K.one := by
    rw [← pw_add, show k + 2 + i + 1 + (l + 1) = k + k + 4 by rw [← h]; lib_nat, x_top K q k hN j]
  have hCD : K.mul (pw K (pw K q' j) (k + 2 + i + 1)) (pw K (pw K q' j) (l + 1)) = K.one := by
    rw [← pw_add, show k + 2 + i + 1 + (l + 1) = k + k + 4 by rw [← h]; lib_nat, x_top K q' k (inv_pow K q q' hq _ hN) j]
  show K.add (pw K (pw K q j) (k + 2 + i + 1)) (K.neg (pw K (pw K q' j) (k + 2 + i + 1)))
    = K.neg (K.add (pw K (pw K q j) (l + 1)) (K.neg (pw K (pw K q' j) (l + 1))))
  generalize pw K (pw K q j) (k + 2 + i + 1) = A at hAB ⊢; generalize pw K (pw K q j) (l + 1) = B at hAB hBD ⊢
  generalize pw K (pw K q' j) (k + 2 + i + 1) = C at hCD ⊢; generalize pw K (pw K q' j) (l + 1) = D at hCD hBD ⊢
  have e : K.add A (K.neg C) = K.add (K.mul A (K.mul B D)) (K.neg (K.mul C (K.mul D B))) := by rw [hBD, show K.mul D B = K.mul B D by lib_ring, hBD]; lib_ring
  have e2 : K.add (K.mul A (K.mul B D)) (K.neg (K.mul C (K.mul D B))) = K.add (K.mul (K.mul A B) D) (K.neg (K.mul (K.mul C D) B)) := by lib_ring
  rw [e, e2, hAB, hCD]; lib_ring

/-- **T(c, k+1) = 0.** -/
theorem T_k1 (q q' : R) (hq : K.mul q q' = K.one) (k : Nat) (hN : pw K q (k + k + 4) = K.one) (c N : Nat) :
    T K q q' N c (k + 1) = K.zero := by
  show sS K (fun j => K.mul (sv K q q' c j) (K.mul (sv K q q' 0 j) (ch K q q' (k + 1) j))) N = K.zero
  rw [congr_sa K q q' hq, sS_congr K _ (fun _ => K.zero) (fun j => by rw [s_k1 K q q' hq k hN j]; lib_ring) N]
  clear hN; induction N with
  | zero => rfl
  | succ n ih => show K.add K.zero (sS K (fun _ => K.zero) n) = K.zero; rw [ih]; lib_ring

/-- **T(c, k+2+i) = − T(c, l) when l + i = k.** -/
theorem T_refl (q q' : R) (hq : K.mul q q' = K.one) (k : Nat) (hN : pw K q (k + k + 4) = K.one) (l i : Nat) (h : l + i = k) (c N : Nat) :
    T K q q' N c (k + 2 + i) = K.neg (T K q q' N c l) := by
  show sS K (fun j => K.mul (sv K q q' c j) (K.mul (sv K q q' 0 j) (ch K q q' (k + 2 + i) j))) N
    = K.neg (sS K (fun j => K.mul (sv K q q' c j) (K.mul (sv K q q' 0 j) (ch K q q' l j))) N)
  rw [congr_sa K q q' hq, congr_sa K q q' hq, ← sS_neg]
  exact sS_congr K _ _ (fun j => by
    rw [s_refl K q q' hq k hN l i h j]; generalize sv K q q' c j = u; generalize sv K q q' l j = v; lib_ring) N

/-- **Pointwise truncation (domain): the level-k relation holds wherever s_0(j) ≠ 0.** -/
theorem point_trunc (hK : NoZD K) (q q' : R) (hq : K.mul q q' = K.one) (k : Nat) (hN : pw K q (k + k + 4) = K.one)
    (a s m : Nat) (h : m + 2 * a + 2 + s = k + 1) (c j : Nat) :
    K.mul (sv K q q' c j) (K.mul (sv K q q' 0 j) (K.mul (ch K q q' (a + s + 1) j) (ch K q q' (a + s + 1 + m) j)))
      = K.mul (sv K q q' c j) (K.mul (sv K q q' 0 j) (LibSU2Char.cgS K (tp K q q' j) K.one a m)) := by
  have z : K.mul (sv K q q' 0 j) (ch K q q' (k + 1) j) = K.zero := by rw [s0_chi K q q' hq, s_k1 K q q' hq k hN j]
  match hK _ _ z with
  | Or.inl h0 => rw [h0]; generalize sv K q q' c j = u; lib_ring
  | Or.inr h1 =>
    show K.mul _ (K.mul _ (K.mul (LibSU2Char.chi K (tp K q q' j) K.one (a + s + 1)) (LibSU2Char.chi K (tp K q q' j) K.one (a + s + 1 + m)))) = _
    rw [LibSU2Level.level_fusion K (tp K q q' j) k h1 a s m h]

theorem bound_a (a s m k : Nat) (h : m + 2 * a + 2 + s = k + 1) : ∀ i, i ≤ a → m + i + i ≤ k := fun i hi =>
  Nat.le_trans (Nat.add_le_add (Nat.add_le_add_left hi m) hi)
    (Nat.le_of_succ_le_succ (show m + a + a + 1 ≤ k + 1 by
      rw [← h, show m + 2 * a + 2 + s = (m + a + a + 1) + (s + 1) by lib_nat]; exact Nat.le_add_right _ _))

/-- **Truncated Verlinde read-off: N_(a+s+1, a+s+1+m)^(m+2 i0) = 1 for i0 ≤ a (m + 2a + 2 + s = k + 1).** -/
theorem verlinde_trunc (hK : NoZD K) (q q' : R) (hq : K.mul q q' = K.one) (N k : Nat) (hNk : N = k + k + 4)
    (hP : ∀ e, e + 1 < N → pw K q (e + 1) ≠ K.one) (hN : pw K q N = K.one)
    (a s m i0 : Nat) (h : m + 2 * a + 2 + s = k + 1) (hi0 : i0 ≤ a) :
    sS K (fun j => K.mul (sv K q q' (m + i0 + i0) j) (K.mul (sv K q q' 0 j) (K.mul (ch K q q' (a + s + 1) j) (ch K q q' (a + s + 1 + m) j)))) N
      = K.neg (K.add (castN K N) (castN K N)) := by
  have hN4 : pw K q (k + k + 4) = K.one := by rw [← hNk]; exact hN
  rw [sS_congr K _ _ (point_trunc K hK q q' hq k hN4 a s m h (m + i0 + i0)) N, lin]
  exact tS_hit K q q' N k hNk hP hK hq hN m i0 a hi0 (bound_a a s m k h)

/-- **Truncated Verlinde read-off: N_(a+s+1, a+s+1+m)^c = 0 for c ≤ k outside {m + 2i : i ≤ a}.** -/
theorem verlinde_trunc_zero (hK : NoZD K) (q q' : R) (hq : K.mul q q' = K.one) (N k : Nat) (hNk : N = k + k + 4)
    (hP : ∀ e, e + 1 < N → pw K q (e + 1) ≠ K.one) (hN : pw K q N = K.one)
    (a s m c : Nat) (h : m + 2 * a + 2 + s = k + 1) (hc : c ≤ k) (hn : ∀ i, i ≤ a → m + i + i ≠ c) :
    sS K (fun j => K.mul (sv K q q' c j) (K.mul (sv K q q' 0 j) (K.mul (ch K q q' (a + s + 1) j) (ch K q q' (a + s + 1 + m) j)))) N
      = K.zero := by
  have hN4 : pw K q (k + k + 4) = K.one := by rw [← hNk]; exact hN
  rw [sS_congr K _ _ (point_trunc K hK q q' hq k hN4 a s m h c) N, lin]
  exact tS_vanish K q q' N k hNk hP hK hq hN c m hc a (bound_a a s m k h) hn

end LibSU2VerlindeTrunc

#print axioms LibSU2VerlindeTrunc.s_k1
#print axioms LibSU2VerlindeTrunc.s_refl
#print axioms LibSU2VerlindeTrunc.T_k1
#print axioms LibSU2VerlindeTrunc.T_refl
#print axioms LibSU2VerlindeTrunc.point_trunc
#print axioms LibSU2VerlindeTrunc.verlinde_trunc
#print axioms LibSU2VerlindeTrunc.verlinde_trunc_zero

#print axioms LibSU2VerlindeTrunc.xy_one
#print axioms LibSU2VerlindeTrunc.x_top
#print axioms LibSU2VerlindeTrunc.bound_a
