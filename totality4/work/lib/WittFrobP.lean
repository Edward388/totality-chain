/-
  lib/WittFrobP.lean — T46 shared library: in characteristic p the Witt Frobenius is the coordinatewise p-th power,
  (F x)_n = x_n^p, for every commutative ring with p = 0 (lib/WittF).
    ghost_cong        if p is not a zero divisor and w_m(a) ≡ w_m(b) mod p^(m+1) for m ≤ n, then a_i ≡ b_i mod p for i ≤ n
    fw_charp          (F x)_n = x_n^p when p = 0
  Proved in the universal ring Z[X_i, Y_i, Z_i] and carried over by evaluation.  Here p = k + 2 is prime.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.WittProj

namespace LibWittFrobP
open DetChain LibRing LibSum LibZp LibRingHm LibFrobRing LibGhostInt LibFrobTower LibWittFun LibWittAny LibWittVT LibWittExist
  LibFrobLift LibWittTeich LibWittF

section Cong
variable {R : Type} (K : CRing R)

theorem pw_add' (x : R) (a : Nat) : ∀ b, pw K x (a + b) = K.mul (pw K x a) (pw K x b)
  | 0 => by show pw K x a = K.mul (pw K x a) K.one; lib_ring
  | b + 1 => by
    show K.mul (pw K x (a + b)) x = K.mul (pw K x a) (K.mul (pw K x b) x)
    rw [pw_add' x a b]; generalize pw K x a = u; generalize pw K x b = v; lib_ring

theorem div_sub_sum (q : R) (m : Nat) (f g : Nat → R) : ∀ N, (∀ j, j < N → Div K q m (sub K (f j) (g j))) →
    Div K q m (sub K (sum (toSemi K) f (rng N)) (sum (toSemi K) g (rng N)))
  | 0, _ => ⟨K.zero, by show sub K K.zero K.zero = _; unfold sub; lib_ring⟩
  | N + 1, h => by
    rw [sum_rng_succ, sum_rng_succ]
    have z : ∀ A B a b : R, sub K (K.add A a) (K.add B b) = K.add (sub K A B) (sub K a b) := by
      intro A B a b; unfold sub; lib_ring
    show Div K q m (sub K (K.add _ (f N)) (K.add _ (g N)))
    rw [z]
    exact div_add K q m (div_sub_sum q m f g N (fun j hj => h j (Nat.lt_succ_of_lt hj))) (h N (Nat.lt_succ_self N))

theorem add_sub_left' : ∀ i d : Nat, i + d - i = d
  | 0, d => by rw [Nat.zero_add]; exact rfl
  | i + 1, d => by rw [Nat.succ_add, Nat.succ_sub_succ]; exact add_sub_left' i d

theorem pw_cancel (q : R) (hq : ∀ a, K.mul q a = K.zero → a = K.zero) : ∀ n c, K.mul (pw K q n) c = K.zero → c = K.zero
  | 0, c, h => by rw [← h]; show c = K.mul K.one c; lib_ring
  | n + 1, c, h => hq c (pw_cancel q hq n (K.mul q c) (by
      rw [← h]; show _ = K.mul (K.mul (pw K q n) q) c; generalize pw K q n = u; lib_ring))

variable (k : Nat) (hp : Prime1 (k + 1)) (hq : ∀ a, K.mul (castN K (k + 2)) a = K.zero → a = K.zero)

include hp hq in
theorem cong_step (a b : Nat → R) (n : Nat) (hprev : ∀ i, i < n → Div K (castN K (k + 2)) 1 (sub K (a i) (b i)))
    (hn : Div K (castN K (k + 2)) (n + 1) (sub K (ghost K k a n) (ghost K k b n))) :
    Div K (castN K (k + 2)) 1 (sub K (a n) (b n)) := by
  let q := castN K (k + 2)
  have hS : Div K q (n + 1) (sub K
      (sum (toSemi K) (fun i => K.mul (pw K q i) (pw K (a i) (Nat.pow (k + 2) (n - i)))) (rng n))
      (sum (toSemi K) (fun i => K.mul (pw K q i) (pw K (b i) (Nat.pow (k + 2) (n - i)))) (rng n))) :=
    div_sub_sum K q (n + 1) _ _ n (fun i hi => by
      obtain ⟨t, ht⟩ := frob_iter K k hp (a i) (b i) (hprev i hi) (n - i)
      refine ⟨t, ?_⟩
      show sub K (K.mul (pw K q i) _) (K.mul (pw K q i) _) = _
      have e : n + 1 = i + (n - i + 1) := by
        obtain ⟨d, hd⟩ := Nat.le.dest (Nat.le_of_lt hi)
        subst hd
        rw [add_sub_left']
        exact rfl
      rw [e, pw_add']
      have z : ∀ c u v : R, sub K (K.mul c u) (K.mul c v) = K.mul c (sub K u v) := by intro c u v; unfold sub; lib_ring
      rw [z, ht]; generalize pw K q i = u; generalize pw K q (n - i + 1) = v; lib_ring)
  obtain ⟨s, hs⟩ := hS
  obtain ⟨t, ht⟩ := hn
  have ea : ∀ x : Nat → R, ghost K k x n = K.add
      (sum (toSemi K) (fun i => K.mul (pw K q i) (pw K (x i) (Nat.pow (k + 2) (n - i)))) (rng n)) (K.mul (pw K q n) (x n)) := by
    intro x
    show sum (toSemi K) _ (rng (n + 1)) = _
    rw [sum_rng_succ, Nat.sub_self]
    show K.add _ (K.mul (pw K q n) (K.mul K.one (x n))) = _
    generalize pw K q n = u; generalize sum (toSemi K) _ (rng n) = w; lib_ring
  rw [ea a, ea b] at ht
  refine ⟨sub K t s, ?_⟩
  have h0 : K.mul (pw K q n) (sub K (sub K (a n) (b n)) (K.mul (pw K q 1) (sub K t s))) = K.zero := by
    have e1 : pw K q (n + 1) = K.mul (pw K q n) (pw K q 1) := pw_add' K q n 1
    rw [e1] at hs ht
    revert hs ht
    generalize sum (toSemi K) (fun i => K.mul (pw K q i) (pw K (a i) (Nat.pow (k + 2) (n - i)))) (rng n) = SA
    generalize sum (toSemi K) (fun i => K.mul (pw K q i) (pw K (b i) (Nat.pow (k + 2) (n - i)))) (rng n) = SB
    generalize pw K q n = u; generalize pw K q 1 = v
    intro hs ht
    have z : K.mul u (sub K (sub K (a n) (b n)) (K.mul v (sub K t s))) =
        K.add (sub K (sub K (K.add SA (K.mul u (a n))) (K.add SB (K.mul u (b n)))) (K.mul (K.mul u v) t))
          (K.neg (sub K (sub K SA SB) (K.mul (K.mul u v) s))) := by unfold sub; lib_ring
    rw [z, ht, hs]; unfold sub; lib_ring
  have h1 := pw_cancel K q hq n _ h0
  have z : sub K (a n) (b n) = K.add (sub K (sub K (a n) (b n)) (K.mul (pw K q 1) (sub K t s))) (K.mul (pw K q 1) (sub K t s)) := by
    unfold sub; lib_ring
  rw [z, h1]; generalize K.mul (pw K q 1) (sub K t s) = w; lib_ring

include hp hq in
/-- **Ghost congruences give coordinate congruences.** -/
theorem ghost_cong (a b : Nat → R) : ∀ N, (∀ m, m < N → Div K (castN K (k + 2)) (m + 1) (sub K (ghost K k a m) (ghost K k b m))) →
    ∀ i, i < N → Div K (castN K (k + 2)) 1 (sub K (a i) (b i))
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | N + 1, h, i, hi => by
    have ih := ghost_cong a b N (fun m hm => h m (Nat.lt_succ_of_lt hm))
    match Nat.le.dest (Nat.le_of_lt_succ hi) with
    | ⟨0, hd⟩ =>
      have e : i = N := hd
      rw [e]
      exact cong_step K k hp hq a b N ih (h N (Nat.lt_succ_self N))
    | ⟨d + 1, hd⟩ => exact ih i (Nat.le.intro (show i + 1 + d = N by rw [← hd]; show i + 1 + d = i + (d + 1); lib_nat))

end Cong

variable {k : Nat} (hp : Prime1 (k + 1))

/-- **In characteristic p, (F x)_n = x_n^p.** -/
theorem fw_charp {S : Type} (L : CRing S) (hc : castN L (k + 2) = L.zero) (x : Nat → S) (n : Nat) :
    Fw hp L x n = pw L (x n) (k + 2) := by
  let B := tw hp (3 * (n + 1 + 1))
  let V := VV hp (n + 1)
  let φ := evT hp L (asg (pr x x)) (3 * (n + 1 + 1))
  have hFx : Adm B.F (fun m => ghost B.K k (V .x) (m + 1)) := adm_B hp n .x
  let Fx := wc B.F (fun m => ghost B.K k (V .x) (m + 1))
  let y : Nat → B.T := fun i => pw B.K (V .x i) (k + 2)
  have hx : ∀ i, i < n + 1 + 1 → φ.f (V .x i) = x i := fun i hi => ev_vv hp L (pr x x) (n + 1) .x i hi
  have hg : ∀ m, m < n + 1 → Div B.K (castN B.K (k + 2)) (m + 1) (sub B.K (ghost B.K k Fx m) (ghost B.K k y m)) := fun m _ =>
    ⟨V .x (m + 1), by
      rw [wc_ghost B.F hp _ hFx m, ghost_succ]
      show sub B.K (B.K.add (ghost B.K k y m) _) (ghost B.K k y m) = _
      generalize ghost B.K k y m = u; unfold sub; lib_ring⟩
  obtain ⟨t, ht⟩ := ghost_cong B.K k hp (fr_nzd B.F) Fx y (n + 1) hg n (Nat.lt_succ_self n)
  have e1 : Fw hp L x n = φ.f (Fx n) := by
    rw [frob_nat hp L B.F φ (V .x) hFx n]
    exact fw_ext hp L _ _ n (fun i hi => (hx i hi).symm)
  have e2 : Fx n = B.K.add (sub B.K (Fx n) (y n)) (y n) := by unfold sub; lib_ring
  rw [e1, e2, ht, φ.add, φ.mul, hm_pw φ, hm_pw φ, hm_castN φ, hc, hx n (Nat.lt_succ_of_lt (Nat.lt_succ_self n))]
  generalize φ.f t = u; generalize pw L (x n) (k + 2) = w
  show L.add (L.mul (L.mul L.one L.zero) u) w = w; lib_ring

end LibWittFrobP

#print axioms LibWittFrobP.pw_add'
#print axioms LibWittFrobP.div_sub_sum
#print axioms LibWittFrobP.add_sub_left'
#print axioms LibWittFrobP.pw_cancel
#print axioms LibWittFrobP.cong_step
#print axioms LibWittFrobP.ghost_cong
#print axioms LibWittFrobP.fw_charp
