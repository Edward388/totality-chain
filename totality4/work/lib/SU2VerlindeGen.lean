/-
  lib/SU2VerlindeGen.lean — T46 shared library: the Verlinde read-off of every untruncated fusion coefficient of
  SU(2) at level k by the S-matrix, at a primitive N-th root of unity q (N = 2k + 4, q q' = 1, domain).
    T c a           Σ_(j<N) s_c(j) s_0(j) chi_a(t_j)
    tS c m b        Σ_(i ≤ b) T c (m + 2i)
    lin, verl_sum   Σ_(j<N) s_c s_0 chi_b chi_(b+m)(t_j) = tS c m b          (Clebsch-Gordan + linearity)
    trich           a = c  or  a = c + (r+1)  or  c = a + (r+1)
    T_eq, T_ne      a, c ≤ k:  T c c = −2N,  a ≠ c -> T c a = 0
    tS_vanish       c ∉ {m + 2i : i ≤ b}  ->  tS c m b = 0
    tS_hit          c = m + 2 i0, i0 ≤ b  ->  tS c m b = −2N
    verlinde        2b + m ≤ k: the S-transform of chi_b chi_(b+m) is −2N at c = m + 2 i0 (i0 ≤ b) and 0 at c ∉ that set
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SU2VerlindeInv

namespace LibSU2VerlindeGen
open DetChain LibRing LibCharOrth LibSU2SMatrix LibSU2VerlindeInv

variable {R : Type} (K : CRing R) (q q' : R) (N : Nat)

/-- T c a = Σ_(j<N) s_c(j) s_0(j) chi_a(t_j). -/
def T (c a : Nat) : R := sS K (fun j => K.mul (sv K q q' c j) (K.mul (sv K q q' 0 j) (ch K q q' a j))) N

/-- tS c m b = Σ_(i ≤ b) T c (m + 2i). -/
def tS (c m : Nat) : Nat → R
  | 0 => T K q q' N c m
  | b + 1 => K.add (tS c m b) (T K q q' N c (m + (b + 1) + (b + 1)))

theorem lin (c m : Nat) : ∀ b,
    sS K (fun j => K.mul (sv K q q' c j) (K.mul (sv K q q' 0 j) (LibSU2Char.cgS K (tp K q q' j) K.one b m))) N = tS K q q' N c m b
  | 0 => rfl
  | b + 1 => by
    show sS K (fun j => K.mul (sv K q q' c j) (K.mul (sv K q q' 0 j)
      (K.add (K.mul K.one (LibSU2Char.cgS K (tp K q q' j) K.one b m)) (LibSU2Char.chi K (tp K q q' j) K.one (m + (b + 1) + (b + 1)))))) N = _
    rw [sS_congr K _ (fun j => K.add (K.mul (sv K q q' c j) (K.mul (sv K q q' 0 j) (LibSU2Char.cgS K (tp K q q' j) K.one b m)))
        (K.mul (sv K q q' c j) (K.mul (sv K q q' 0 j) (ch K q q' (m + (b + 1) + (b + 1)) j))))
      (fun j => by
        show _ = K.add _ (K.mul (sv K q q' c j) (K.mul (sv K q q' 0 j) (LibSU2Char.chi K (tp K q q' j) K.one (m + (b + 1) + (b + 1)))))
        generalize sv K q q' c j = u; generalize sv K q q' 0 j = v; generalize LibSU2Char.cgS K (tp K q q' j) K.one b m = x
        generalize LibSU2Char.chi K (tp K q q' j) K.one (m + (b + 1) + (b + 1)) = y; lib_ring) N,
      sS_add, lin c m b]
    rfl

/-- **The S-transform of chi_b chi_(b+m) is tS c m b.** -/
theorem verl_sum (c b m : Nat) :
    sS K (fun j => K.mul (sv K q q' c j) (K.mul (sv K q q' 0 j) (K.mul (ch K q q' b j) (ch K q q' (b + m) j)))) N = tS K q q' N c m b := by
  rw [← lin]
  exact sS_congr K _ _ (fun j => by
    show K.mul _ (K.mul _ (K.mul (LibSU2Char.chi K (tp K q q' j) K.one b) (LibSU2Char.chi K (tp K q q' j) K.one (b + m)))) = _
    rw [(LibSU2Char.cg_char K (tp K q q' j) K.one b).1 m]) N

theorem trich : ∀ a c : Nat, a = c ∨ (∃ r, a = c + (r + 1)) ∨ (∃ r, c = a + (r + 1))
  | 0, 0 => Or.inl rfl
  | 0, c + 1 => Or.inr (Or.inr ⟨c, by show c + 1 = 0 + (c + 1); lib_nat⟩)
  | a + 1, 0 => Or.inr (Or.inl ⟨a, by show a + 1 = 0 + (a + 1); lib_nat⟩)
  | a + 1, c + 1 => match trich a c with
    | Or.inl h => Or.inl (congrArg (· + 1) h)
    | Or.inr (Or.inl ⟨r, h⟩) => Or.inr (Or.inl ⟨r, by rw [h]; lib_nat⟩)
    | Or.inr (Or.inr ⟨r, h⟩) => Or.inr (Or.inr ⟨r, by rw [h]; lib_nat⟩)

theorem lt_N (k : Nat) (hNk : N = k + k + 4) (x : Nat) (h : x ≤ k + k + 2) : x < N := by
  rw [hNk]
  exact Nat.lt_of_le_of_lt h (Nat.lt_succ_of_le (Nat.le_succ (k + k + 2)))

theorem k_le (k : Nat) : k ≤ k + k + 2 := by
  rw [show k + k + 2 = k + (k + 2) by lib_nat]; exact Nat.le_add_right k (k + 2)

theorem idx_lt (m i j : Nat) (h : i < j) : m + i + i < m + j + j :=
  Nat.add_lt_add (Nat.add_lt_add_left h m) h

section bounds
variable (k : Nat) (hNk : N = k + k + 4) (hP : ∀ e, e + 1 < N → pw K q (e + 1) ≠ K.one)
include hNk hP

theorem pne (e : Nat) (h : e + 1 ≤ k + k + 2) : pw K q (e + 1) ≠ K.one := hP e (lt_N N k hNk (e + 1) h)

theorem T_eq (hK : NoZD K) (hq : K.mul q q' = K.one) (hN : pw K q N = K.one) (c : Nat) (hc : c ≤ k) :
    T K q q' N c c = K.neg (K.add (castN K N) (castN K N)) :=
  inv_diag K hK q q' hq N hN c (pne K q N k hNk hP (2 * c + 0 + 1)
    (by rw [show 2 * c + 0 + 1 + 1 = c + c + 2 by lib_nat]; exact Nat.add_le_add (Nat.add_le_add hc hc) (Nat.le_refl 2)))

theorem T_ne (hK : NoZD K) (hq : K.mul q q' = K.one) (hN : pw K q N = K.one) (a c : Nat) (ha : a ≤ k) (hc : c ≤ k) (hne : a ≠ c) :
    T K q q' N c a = K.zero := by
  match trich a c with
  | Or.inl h => exact absurd h hne
  | Or.inr (Or.inl ⟨r, h⟩) =>
    subst h
    exact inv_down K hK q q' hq N hN c r
      (pne K q N k hNk hP r (Nat.le_trans (Nat.le_trans (Nat.le_add_left (r + 1) c) ha) (k_le k)))
      (pne K q N k hNk hP (2 * c + (r + 1) + 1)
        (by rw [show 2 * c + (r + 1) + 1 + 1 = c + (c + (r + 1)) + 2 by lib_nat]; exact Nat.add_le_add (Nat.add_le_add hc ha) (Nat.le_refl 2)))
  | Or.inr (Or.inr ⟨r, h⟩) =>
    subst h
    exact inv_up K hK q q' hq N hN a r
      (pne K q N k hNk hP r (Nat.le_trans (Nat.le_trans (Nat.le_add_left (r + 1) a) hc) (k_le k)))
      (pne K q N k hNk hP (2 * a + (r + 1) + 1)
        (by rw [show 2 * a + (r + 1) + 1 + 1 = a + (a + (r + 1)) + 2 by lib_nat]; exact Nat.add_le_add (Nat.add_le_add ha hc) (Nat.le_refl 2)))

/-- **c outside {m + 2i : i ≤ b}: tS c m b = 0.** -/
theorem tS_vanish (hK : NoZD K) (hq : K.mul q q' = K.one) (hN : pw K q N = K.one) (c m : Nat) (hc : c ≤ k) : ∀ b,
    (∀ i, i ≤ b → m + i + i ≤ k) → (∀ i, i ≤ b → m + i + i ≠ c) → tS K q q' N c m b = K.zero
  | 0, hb, hn => T_ne K q q' N k hNk hP hK hq hN m c (hb 0 (Nat.le_refl 0)) hc (hn 0 (Nat.le_refl 0))
  | b + 1, hb, hn => by
    show K.add (tS K q q' N c m b) (T K q q' N c (m + (b + 1) + (b + 1))) = K.zero
    rw [tS_vanish hK hq hN c m hc b (fun i hi => hb i (Nat.le_succ_of_le hi)) (fun i hi => hn i (Nat.le_succ_of_le hi)),
      T_ne K q q' N k hNk hP hK hq hN _ c (hb (b + 1) (Nat.le_refl _)) hc (hn (b + 1) (Nat.le_refl _))]
    lib_ring

/-- **c = m + 2 i0 with i0 ≤ b: tS c m b = −2N.** -/
theorem tS_hit (hK : NoZD K) (hq : K.mul q q' = K.one) (hN : pw K q N = K.one) (m i0 : Nat) : ∀ b,
    i0 ≤ b → (∀ i, i ≤ b → m + i + i ≤ k) → tS K q q' N (m + i0 + i0) m b = K.neg (K.add (castN K N) (castN K N))
  | 0, h0, hb => by
    have e : i0 = 0 := Nat.eq_zero_of_le_zero h0
    subst e
    exact T_eq K q q' N k hNk hP hK hq hN m (hb 0 (Nat.le_refl 0))
  | b + 1, h0, hb => by
    show K.add (tS K q q' N (m + i0 + i0) m b) (T K q q' N (m + i0 + i0) (m + (b + 1) + (b + 1))) = _
    have hc : m + i0 + i0 ≤ k := hb i0 h0
    match Nat.lt_or_ge b i0 with
    | Or.inl hlt =>
      have e : i0 = b + 1 := Nat.le_antisymm h0 hlt
      subst e
      rw [tS_vanish K q q' N k hNk hP hK hq hN _ m hc b (fun i hi => hb i (Nat.le_succ_of_le hi))
          (fun i hi => Nat.ne_of_lt (idx_lt m i (b + 1) (Nat.lt_succ_of_le hi))),
        T_eq K q q' N k hNk hP hK hq hN _ hc]
      generalize castN K N = n; lib_ring
    | Or.inr hge =>
      rw [tS_hit hK hq hN m i0 b hge (fun i hi => hb i (Nat.le_succ_of_le hi)),
        T_ne K q q' N k hNk hP hK hq hN _ _ (hb (b + 1) (Nat.le_refl _)) hc
          (fun e => Nat.ne_of_lt (idx_lt m i0 (b + 1) (Nat.lt_succ_of_le hge)) e.symm)]
      generalize castN K N = n; lib_ring

/-- **Verlinde read-off: N_(b,b+m)^(m+2 i0) = 1 for i0 ≤ b (2b + m ≤ k).** -/
theorem verlinde (hK : NoZD K) (hq : K.mul q q' = K.one) (hN : pw K q N = K.one) (b m i0 : Nat) (hi0 : i0 ≤ b)
    (hbm : m + b + b ≤ k) :
    sS K (fun j => K.mul (sv K q q' (m + i0 + i0) j) (K.mul (sv K q q' 0 j) (K.mul (ch K q q' b j) (ch K q q' (b + m) j)))) N
      = K.neg (K.add (castN K N) (castN K N)) := by
  rw [verl_sum]
  exact tS_hit K q q' N k hNk hP hK hq hN m i0 b hi0
    (fun i hi => Nat.le_trans (Nat.add_le_add (Nat.add_le_add_left hi m) hi) hbm)

/-- **Verlinde read-off: N_(b,b+m)^c = 0 for c ≤ k outside {m + 2i : i ≤ b}.** -/
theorem verlinde_zero (hK : NoZD K) (hq : K.mul q q' = K.one) (hN : pw K q N = K.one) (b m c : Nat) (hc : c ≤ k)
    (hbm : m + b + b ≤ k) (hn : ∀ i, i ≤ b → m + i + i ≠ c) :
    sS K (fun j => K.mul (sv K q q' c j) (K.mul (sv K q q' 0 j) (K.mul (ch K q q' b j) (ch K q q' (b + m) j)))) N = K.zero := by
  rw [verl_sum]
  exact tS_vanish K q q' N k hNk hP hK hq hN c m hc b
    (fun i hi => Nat.le_trans (Nat.add_le_add (Nat.add_le_add_left hi m) hi) hbm) hn

end bounds

end LibSU2VerlindeGen

#print axioms LibSU2VerlindeGen.lin
#print axioms LibSU2VerlindeGen.verl_sum
#print axioms LibSU2VerlindeGen.trich
#print axioms LibSU2VerlindeGen.T_eq
#print axioms LibSU2VerlindeGen.T_ne
#print axioms LibSU2VerlindeGen.tS_vanish
#print axioms LibSU2VerlindeGen.tS_hit
#print axioms LibSU2VerlindeGen.verlinde
#print axioms LibSU2VerlindeGen.verlinde_zero

#print axioms LibSU2VerlindeGen.lt_N
#print axioms LibSU2VerlindeGen.k_le
#print axioms LibSU2VerlindeGen.idx_lt
#print axioms LibSU2VerlindeGen.pne
