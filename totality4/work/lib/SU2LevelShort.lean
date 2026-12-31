/-
  lib/SU2LevelShort.lean — T46 shared library: power sums of t_j = q^j + q'^j (q a primitive N-th root of unity,
  q q' = 1, domain) as free walk counts Fr (lib/SU2PathRefl), and closed level-k walks of length m < 2k + 4.
    L q a m        Σ_(j<N) (q^j)^a t_j^m
    L_succ, L_zero L(a+1, m+1) = L(a+2, m) + L(a, m);  L(0, m+1) = L(1, m) + L'(1, m)
    L_base         L(a, 0) = N [a = 0] for a < N
    L_short        m + a < N  ->  Σ_(j<N) (q^j)^a t_j^m = N Fr(m, a), also with q' for q
    pow_short      m < N  ->  Σ_(j<N) t_j^m = N Fr(m, 0)
    Fr_mid         Fr(2u, 0) = C(2u, u)
    trace_short    N = 2k + 4, m < N  ->  2 Σ_(i≤k) V k i m i + 2^m + (−2)^m = N Fr(m, 0)   (N ≠ 0 in the ring)
    short_check    the same count in Nat at k = 1, 2, 3
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SU2LevelTrace

namespace LibSU2LevelShort
open DetChain LibRing LibCharOrth LibBinom LibSU2SMatrix LibSU2VerlindeInv LibSU2Walks LibSU2WalkImages LibSU2PathCK
  LibSU2PathRefl LibSU2LevelStart LibSU2LevelTrace

section
variable {R : Type} (K : CRing R)

/-- Σ_(j<N) (p^j)^a (q^j + q'^j)^m. -/
def L (q q' p : R) (N a m : Nat) : R := sS K (fun j => K.mul (pw K (pw K p j) a) (pw K (tp K q q' j) m)) N

theorem L_succ (q q' : R) (hq : K.mul q q' = K.one) (N a m : Nat) :
    L K q q' q N (a + 1) (m + 1) = K.add (L K q q' q N (a + 2) m) (L K q q' q N a m) ∧
    L K q q' q' N (a + 1) (m + 1) = K.add (L K q q' q' N (a + 2) m) (L K q q' q' N a m) := by
  unfold L
  refine ⟨?_, ?_⟩
  · rw [← sS_add]
    refine sS_congr K _ _ (fun j => ?_) N
    have h := xy1 K q q' hq j
    show K.mul (K.mul (pw K (pw K q j) a) (pw K q j)) (K.mul (pw K (tp K q q' j) m) (K.add (pw K q j) (pw K q' j)))
      = K.add (K.mul (K.mul (K.mul (pw K (pw K q j) a) (pw K q j)) (pw K q j)) (pw K (tp K q q' j) m)) (K.mul (pw K (pw K q j) a) (pw K (tp K q q' j) m))
    generalize pw K (pw K q j) a = u; generalize pw K (tp K q q' j) m = v
    generalize pw K q j = x at h ⊢; generalize pw K q' j = y at h ⊢
    have r : K.mul (K.mul u x) (K.mul v (K.add x y)) = K.add (K.mul (K.mul (K.mul u x) x) v) (K.mul (K.mul u v) (K.mul x y)) := by lib_ring
    rw [r, h]; lib_ring
  · rw [← sS_add]
    refine sS_congr K _ _ (fun j => ?_) N
    have h := xy1 K q q' hq j
    show K.mul (K.mul (pw K (pw K q' j) a) (pw K q' j)) (K.mul (pw K (tp K q q' j) m) (K.add (pw K q j) (pw K q' j)))
      = K.add (K.mul (K.mul (K.mul (pw K (pw K q' j) a) (pw K q' j)) (pw K q' j)) (pw K (tp K q q' j) m)) (K.mul (pw K (pw K q' j) a) (pw K (tp K q q' j) m))
    generalize pw K (pw K q' j) a = u; generalize pw K (tp K q q' j) m = v
    generalize pw K q j = x at h ⊢; generalize pw K q' j = y at h ⊢
    have r : K.mul (K.mul u y) (K.mul v (K.add x y)) = K.add (K.mul (K.mul (K.mul u y) y) v) (K.mul (K.mul u v) (K.mul x y)) := by lib_ring
    rw [r, h]; lib_ring

theorem L_zero (q q' p : R) (N m : Nat) :
    L K q q' p N 0 (m + 1) = K.add (L K q q' q N 1 m) (L K q q' q' N 1 m) := by
  unfold L
  rw [← sS_add]
  refine sS_congr K _ _ (fun j => ?_) N
  show K.mul K.one (K.mul (pw K (tp K q q' j) m) (K.add (pw K q j) (pw K q' j)))
    = K.add (K.mul (K.mul K.one (pw K q j)) (pw K (tp K q q' j) m)) (K.mul (K.mul K.one (pw K q' j)) (pw K (tp K q q' j) m))
  generalize pw K (tp K q q' j) m = v; generalize pw K q j = x; generalize pw K q' j = y; lib_ring

theorem sum_one : ∀ N, sS K (fun _ => K.one) N = castN K N
  | 0 => rfl
  | N + 1 => by show K.add K.one (sS K (fun _ => K.one) N) = K.add K.one (castN K N); rw [sum_one N]

theorem L_base (hK : NoZD K) (q q' p : R) (N : Nat) (hP : ∀ e, e + 1 < N → pw K p (e + 1) ≠ K.one) (hN : pw K p N = K.one) :
    ∀ a, a < N → L K q q' p N a 0 = K.mul (castN K N) (castN K (dl 0 a))
  | 0, _ => by
    show sS K (fun _ => K.mul K.one K.one) N = K.mul (castN K N) (K.add K.one K.zero)
    rw [sS_congr K _ (fun _ => K.one) (fun _ => by lib_ring) N, sum_one]
    generalize castN K N = n; lib_ring
  | a + 1, h => by
    show sS K (fun j => K.mul (pw K (pw K p j) (a + 1)) K.one) N = K.mul (castN K N) K.zero
    rw [sS_congr K _ (fun j => pw K (pw K p (a + 1)) j) (fun j => by
        rw [pw_swap]; generalize pw K (pw K p (a + 1)) j = x; lib_ring) N, sS_gS, gS_root K hK p N hN (a + 1) (hP a h)]
    generalize castN K N = n; lib_ring

theorem lt_two {m a N : Nat} (h : m + 1 + (a + 1) < N) : m + (a + 2) < N := by
  rw [show m + (a + 2) = m + 1 + (a + 1) by lib_nat]; exact h

theorem lt_same {m a N : Nat} (h : m + 1 + (a + 1) < N) : m + a < N :=
  Nat.lt_of_le_of_lt (Nat.le.intro (k := 2) (by lib_nat)) h

/-- **Weighted power sums are free walk counts below the period.** -/
theorem L_short (hK : NoZD K) (q q' : R) (hq : K.mul q q' = K.one) (N : Nat)
    (hP : ∀ e, e + 1 < N → pw K q (e + 1) ≠ K.one) (hN : pw K q N = K.one) : ∀ m a, m + a < N →
    L K q q' q N a m = K.mul (castN K N) (castN K (Fr m a)) ∧ L K q q' q' N a m = K.mul (castN K N) (castN K (Fr m a))
  | 0, a, h => by
    have h' : a < N := by rw [Nat.zero_add] at h; exact h
    exact ⟨L_base K hK q q' q N hP hN a h',
      L_base K hK q q' q' N (fun e he => inv_ne K q q' hq _ (hP e he)) (inv_pow K q q' hq N hN) a h'⟩
  | m + 1, 0, h => by
    have ih := L_short hK q q' hq N hP hN m 1 h
    have s : K.add (L K q q' q N 1 m) (L K q q' q' N 1 m) = K.mul (castN K N) (castN K (Fr (m + 1) 0)) := by
      rw [ih.1, ih.2, Fr_succ0, two_mul', cadd]
      generalize castN K N = n; generalize castN K (Fr m 1) = f; lib_ring
    exact ⟨(L_zero K q q' q N m).trans s, (L_zero K q q' q' N m).trans s⟩
  | m + 1, a + 1, h => by
    have i1 := L_short hK q q' hq N hP hN m (a + 2) (lt_two h)
    have i0 := L_short hK q q' hq N hP hN m a (lt_same h)
    have e := L_succ K q q' hq N a m
    refine ⟨?_, ?_⟩
    · rw [e.1, i1.1, i0.1, Fr_succ, cadd]
      generalize castN K N = n; generalize castN K (Fr m a) = f; generalize castN K (Fr m (a + 2)) = g; lib_ring
    · rw [e.2, i1.2, i0.2, Fr_succ, cadd]
      generalize castN K N = n; generalize castN K (Fr m a) = f; generalize castN K (Fr m (a + 2)) = g; lib_ring

/-- **Σ_(j<N) t_j^m = N Fr(m, 0) for m < N.** -/
theorem pow_short (hK : NoZD K) (q q' : R) (hq : K.mul q q' = K.one) (N : Nat)
    (hP : ∀ e, e + 1 < N → pw K q (e + 1) ≠ K.one) (hN : pw K q N = K.one) (m : Nat) (h : m < N) :
    sS K (fun j => pw K (tp K q q' j) m) N = K.mul (castN K N) (castN K (Fr m 0)) := by
  rw [← (L_short K hK q q' hq N hP hN m 0 h).1]
  exact sS_congr K _ _ (fun j => by
    show _ = K.mul K.one (pw K (tp K q q' j) m)
    generalize pw K (tp K q q' j) m = x; lib_ring) N

/-- **Closed walks shorter than the period: 2 tr + 2^m + (−2)^m = N Fr(m, 0), N = 2k + 4.** -/
theorem trace_short (hK : NoZD K) (q q' : R) (hq : K.mul q q' = K.one) (k : Nat)
    (hP : ∀ e, e + 1 < k + k + 4 → pw K q (e + 1) ≠ K.one) (hN : pw K q (k + k + 4) = K.one)
    (h0 : castN K (k + k + 4) ≠ K.zero) (m : Nat) (h : m < k + k + 4) :
    K.add (K.add (tr K k m) (tr K k m))
        (K.add (pw K (K.add K.one K.one) m) (pw K (K.add (K.neg K.one) (K.neg K.one)) m))
      = K.mul (castN K (k + k + 4)) (castN K (Fr m 0)) :=
  (trace_formula K q q' hq k hP hN hK h0 m).trans (pow_short K hK q q' hq (k + k + 4) hP hN m h)

end

/-- **Fr(2u, 0) is the central binomial coefficient.** -/
theorem Fr_mid (u : Nat) : Fr (2 * u) 0 = C (2 * u) u := by
  have e := Fr_binom 0 u
  rw [Nat.zero_add] at e; exact e

/-- **The count in Nat at k = 1 (m = 4), k = 2 (m = 6), k = 3 (m = 4), with C(4,2) = 6, C(6,3) = 20.** -/
theorem short_check :
    2 * sN (fun i => V 1 i 4 i) 2 + 2 * 2 ^ 4 = 6 * Fr 4 0 ∧
    2 * sN (fun i => V 2 i 6 i) 3 + 2 * 2 ^ 6 = 8 * Fr 6 0 ∧
    2 * sN (fun i => V 3 i 4 i) 4 + 2 * 2 ^ 4 = 10 * Fr 4 0 := by decide

end LibSU2LevelShort

#print axioms LibSU2LevelShort.L_succ
#print axioms LibSU2LevelShort.L_zero
#print axioms LibSU2LevelShort.L_base
#print axioms LibSU2LevelShort.L_short
#print axioms LibSU2LevelShort.pow_short
#print axioms LibSU2LevelShort.trace_short
#print axioms LibSU2LevelShort.Fr_mid
#print axioms LibSU2LevelShort.short_check

#print axioms LibSU2LevelShort.sum_one
#print axioms LibSU2LevelShort.lt_two
#print axioms LibSU2LevelShort.lt_same
