/-
  lib/SU2WalkSpec.lean — T46 shared library: the S-matrix (spectral) formula for walk counts on the path graph
  {0, ..., k}: at a primitive N-th root of unity q (N = 2k + 4, q q' = 1, domain),
      Σ_(j<N) s_c(j) s_0(j) t_j^m = −2N · W_k(m, c)      (c ≤ k),  t_j = q^j + q'^j.
    sS_mul_left, sS_swap   scalar pull-out and interchange of finite sums
    single                 a sum whose terms vanish off n = c equals its c-th term
    point_walk             domain: s_c s_0 t_j^m = s_c s_0 Σ_(n ≤ k) W_k(m,n) chi_n(t_j)
    walk_swap              Σ_j s_c s_0 Σ_n w_n chi_n(t_j) = Σ_n w_n T(c, n)
    walk_spectral          Σ_(j<N) s_c s_0 t_j^m = −2N W_k(m, c)
    closed_walks           c = 0: Σ_(j<N) s_0(j)^2 t_j^m = −2N W_k(m, 0)   (closed walks)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SU2VerlindeTrunc
import lib.SU2Walks

namespace LibSU2WalkSpec
open DetChain LibRing LibCharOrth LibSU2SMatrix LibSU2VerlindeInv LibSU2VerlindeGen LibSU2VerlindeTrunc LibSU2Walks

variable {R : Type} (K : CRing R)

theorem sS_mul_left (a : R) (f : Nat → R) : ∀ N, sS K (fun j => K.mul a (f j)) N = K.mul a (sS K f N)
  | 0 => by show K.zero = K.mul a K.zero; lib_ring
  | N + 1 => by
    show K.add (K.mul a (f N)) (sS K (fun j => K.mul a (f j)) N) = K.mul a (K.add (f N) (sS K f N))
    rw [sS_mul_left a f N]; generalize f N = x; generalize sS K f N = S; lib_ring

theorem sS_zero : ∀ M, sS K (fun _ => K.zero) M = K.zero
  | 0 => rfl
  | M + 1 => by show K.add K.zero (sS K (fun _ => K.zero) M) = K.zero; rw [sS_zero M]; lib_ring

theorem sS_swap (F : Nat → Nat → R) (M : Nat) : ∀ N,
    sS K (fun j => sS K (fun n => F j n) M) N = sS K (fun n => sS K (fun j => F j n) N) M
  | 0 => (sS_zero K M).symm
  | N + 1 => by
    show K.add (sS K (fun n => F N n) M) (sS K (fun j => sS K (fun n => F j n) M) N)
      = sS K (fun n => K.add (F N n) (sS K (fun j => F j n) N)) M
    rw [sS_add, sS_swap F M N]

/-- **A sum whose terms vanish off n = c is its c-th term.** -/
theorem single (w g : Nat → R) (c : Nat) : ∀ M, (∀ n, n < M → n ≠ c → g n = K.zero) → c < M →
    sS K (fun n => K.mul (w n) (g n)) M = K.mul (w c) (g c)
  | 0, _, hc => absurd hc (Nat.not_lt_zero c)
  | M + 1, hg, hc => by
    show K.add (K.mul (w M) (g M)) (sS K (fun n => K.mul (w n) (g n)) M) = _
    match Nat.lt_or_ge c M with
    | Or.inl hlt =>
      rw [hg M (Nat.lt_succ_self M) (fun e => Nat.lt_irrefl c (e ▸ hlt)),
        single w g c M (fun n hn hne => hg n (Nat.lt_succ_of_lt hn) hne) hlt]
      generalize K.mul (w c) (g c) = x; generalize w M = y; lib_ring
    | Or.inr hge =>
      have e : c = M := Nat.le_antisymm (Nat.le_of_lt_succ hc) hge
      subst e
      rw [sS_congr_lt K _ (fun _ => K.zero) c (fun n hn => by
          rw [hg n (Nat.lt_succ_of_lt hn) (Nat.ne_of_lt hn)]; generalize w n = y; lib_ring), sS_zero]
      generalize K.mul (w c) (g c) = x; lib_ring

/-- **Pointwise (domain): s_c s_0 t_j^m = s_c s_0 Σ_(n ≤ k) W_k(m,n) chi_n(t_j).** -/
theorem point_walk (hK : NoZD K) (q q' : R) (hq : K.mul q q' = K.one) (k : Nat) (hN : pw K q (k + k + 4) = K.one) (c m j : Nat) :
    K.mul (sv K q q' c j) (K.mul (sv K q q' 0 j) (pw K (tp K q q' j) m))
      = K.mul (sv K q q' c j) (K.mul (sv K q q' 0 j) (sS K (fun n => K.mul (castN K (W k m n)) (ch K q q' n j)) (k + 1))) := by
  have z : K.mul (sv K q q' 0 j) (ch K q q' (k + 1) j) = K.zero := by rw [s0_chi K q q' hq, s_k1 K q q' hq k hN j]
  match hK _ _ z with
  | Or.inl h0 => rw [h0]; generalize sv K q q' c j = u; generalize pw K (tp K q q' j) m = x; lib_ring
  | Or.inr h1 => rw [walk_expand K (tp K q q' j) k h1 m]; rfl

/-- **Interchange: Σ_j s_c s_0 Σ_n w_n chi_n(t_j) = Σ_n w_n T(c, n).** -/
theorem walk_swap (q q' : R) (w : Nat → R) (c M N : Nat) :
    sS K (fun j => K.mul (sv K q q' c j) (K.mul (sv K q q' 0 j) (sS K (fun n => K.mul (w n) (ch K q q' n j)) M))) N
      = sS K (fun n => K.mul (w n) (T K q q' N c n)) M := by
  rw [sS_congr K _ (fun j => sS K (fun n => K.mul (w n) (K.mul (sv K q q' c j) (K.mul (sv K q q' 0 j) (ch K q q' n j)))) M)
      (fun j => by
        rw [← sS_mul_left, ← sS_mul_left]
        exact sS_congr K _ _ (fun n => by
          generalize sv K q q' c j = u; generalize sv K q q' 0 j = v; generalize w n = x; generalize ch K q q' n j = y; lib_ring) M) N,
    sS_swap]
  exact sS_congr K _ _ (fun n => sS_mul_left K (w n) _ N) M

/-- **Spectral formula: Σ_(j<N) s_c s_0 t_j^m = −2N W_k(m, c).** -/
theorem walk_spectral (hK : NoZD K) (q q' : R) (hq : K.mul q q' = K.one) (N k : Nat) (hNk : N = k + k + 4)
    (hP : ∀ e, e + 1 < N → pw K q (e + 1) ≠ K.one) (hN : pw K q N = K.one) (m c : Nat) (hc : c ≤ k) :
    sS K (fun j => K.mul (sv K q q' c j) (K.mul (sv K q q' 0 j) (pw K (tp K q q' j) m))) N
      = K.mul (castN K (W k m c)) (K.neg (K.add (castN K N) (castN K N))) := by
  have hN4 : pw K q (k + k + 4) = K.one := by rw [← hNk]; exact hN
  rw [sS_congr K _ _ (point_walk K hK q q' hq k hN4 c m) N, walk_swap,
    single K _ _ c (k + 1) (fun n hn hne => T_ne K q q' N k hNk hP hK hq hN n c (Nat.le_of_lt_succ hn) hc hne)
      (Nat.lt_succ_of_le hc),
    T_eq K q q' N k hNk hP hK hq hN c hc]

/-- **Closed walks: Σ_(j<N) s_0(j)^2 t_j^m = −2N W_k(m, 0).** -/
theorem closed_walks (hK : NoZD K) (q q' : R) (hq : K.mul q q' = K.one) (N k : Nat) (hNk : N = k + k + 4)
    (hP : ∀ e, e + 1 < N → pw K q (e + 1) ≠ K.one) (hN : pw K q N = K.one) (m : Nat) :
    sS K (fun j => K.mul (sv K q q' 0 j) (K.mul (sv K q q' 0 j) (pw K (tp K q q' j) m))) N
      = K.mul (castN K (W k m 0)) (K.neg (K.add (castN K N) (castN K N))) :=
  walk_spectral K hK q q' hq N k hNk hP hN m 0 (Nat.zero_le k)

end LibSU2WalkSpec

#print axioms LibSU2WalkSpec.sS_swap
#print axioms LibSU2WalkSpec.single
#print axioms LibSU2WalkSpec.point_walk
#print axioms LibSU2WalkSpec.walk_swap
#print axioms LibSU2WalkSpec.walk_spectral
#print axioms LibSU2WalkSpec.closed_walks

#print axioms LibSU2WalkSpec.sS_mul_left
#print axioms LibSU2WalkSpec.sS_zero
