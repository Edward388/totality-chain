/-
  lib/WittGhostCong.lean — T46 shared library: coordinate congruences mod p and ghost congruences mod p^(n+1)
  (the congruences behind Fontaine's map θ).
    ghost_of_cong     a_i ≡ b_i mod p for i ≤ n  ⇒  w_n(a) ≡ w_n(b) mod p^(n+1)   (any commutative ring)
    cong_iff_ghost    the converse holds when p is not a zero divisor (lib/WittFrobP.ghost_cong)
    wadd_cong, wmul_cong   if p is not a zero divisor, the Witt sum and product respect coordinatewise congruence mod p
  Here p = k + 2 is prime.  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.WittVFp

namespace LibWittGhostCong
open DetChain LibRing LibSum LibZp LibGhostInt LibWittAny LibFrobLift LibWittFrobP

variable {R : Type} (K : CRing R) (k : Nat) (hp : Prime1 (k + 1))

include hp in
/-- **Coordinate congruences mod p give ghost congruences mod p^(n+1).** -/
theorem ghost_of_cong (a b : Nat → R) (n : Nat) (h : ∀ i, i < n + 1 → Div K (castN K (k + 2)) 1 (sub K (a i) (b i))) :
    Div K (castN K (k + 2)) (n + 1) (sub K (ghost K k a n) (ghost K k b n)) :=
  div_sub_sum K _ (n + 1) _ _ (n + 1) (fun i hi => by
    let q := castN K (k + 2)
    obtain ⟨t, ht⟩ := frob_iter K k hp (a i) (b i) (h i hi) (n - i)
    refine ⟨t, ?_⟩
    show sub K (K.mul (pw K q i) _) (K.mul (pw K q i) _) = _
    have e : n + 1 = i + (n - i + 1) := by
      obtain ⟨d, hd⟩ := Nat.le.dest (Nat.le_of_lt_succ hi)
      subst hd
      rw [add_sub_left']
      exact rfl
    rw [e, pw_add']
    have z : ∀ c u v : R, sub K (K.mul c u) (K.mul c v) = K.mul c (sub K u v) := by intro c u v; unfold sub; lib_ring
    rw [z, ht]; generalize pw K q i = u; generalize pw K q (n - i + 1) = v; lib_ring)

variable (hq : ∀ a, K.mul (castN K (k + 2)) a = K.zero → a = K.zero)

include hp hq in
/-- **Coordinate congruences ↔ ghost congruences when p is not a zero divisor.** -/
theorem cong_iff_ghost (a b : Nat → R) (N : Nat) :
    (∀ i, i < N → Div K (castN K (k + 2)) 1 (sub K (a i) (b i))) ↔
    (∀ m, m < N → Div K (castN K (k + 2)) (m + 1) (sub K (ghost K k a m) (ghost K k b m))) :=
  ⟨fun h m hm => ghost_of_cong K k hp a b m (fun i hi => h i (Nat.lt_of_lt_of_le hi hm)),
   fun h => ghost_cong K k hp hq a b N h⟩

theorem div_sub_add (q : R) (m : Nat) (a b c d : R) (h1 : Div K q m (sub K a c)) (h2 : Div K q m (sub K b d)) :
    Div K q m (sub K (K.add a b) (K.add c d)) := by
  have z : sub K (K.add a b) (K.add c d) = K.add (sub K a c) (sub K b d) := by unfold sub; lib_ring
  rw [z]; exact div_add K q m h1 h2

theorem div_sub_mul (q : R) (m : Nat) (a b c d : R) (h1 : Div K q m (sub K a c)) (h2 : Div K q m (sub K b d)) :
    Div K q m (sub K (K.mul a b) (K.mul c d)) := by
  have z : sub K (K.mul a b) (K.mul c d) = K.add (K.mul (sub K a c) b) (K.mul (sub K b d) c) := by unfold sub; lib_ring
  rw [z]; exact div_add K q m (div_mul K q m h1 b) (div_mul K q m h2 c)

include hp hq in
/-- **The Witt sum respects congruence mod p.** -/
theorem wadd_cong (a b a' b' : Nat → R) (N : Nat) (ha : ∀ i, i < N → Div K (castN K (k + 2)) 1 (sub K (a i) (a' i)))
    (hb : ∀ i, i < N → Div K (castN K (k + 2)) 1 (sub K (b i) (b' i))) :
    ∀ i, i < N → Div K (castN K (k + 2)) 1 (sub K (wadd hp K a b i) (wadd hp K a' b' i)) :=
  ghost_cong K k hp hq _ _ N (fun m hm => by
    rw [wghost_add, wghost_add]
    exact div_sub_add K _ _ _ _ _ _ (ghost_of_cong K k hp a a' m (fun i hi => ha i (Nat.lt_of_lt_of_le hi hm)))
      (ghost_of_cong K k hp b b' m (fun i hi => hb i (Nat.lt_of_lt_of_le hi hm))))

include hp hq in
/-- **The Witt product respects congruence mod p.** -/
theorem wmul_cong (a b a' b' : Nat → R) (N : Nat) (ha : ∀ i, i < N → Div K (castN K (k + 2)) 1 (sub K (a i) (a' i)))
    (hb : ∀ i, i < N → Div K (castN K (k + 2)) 1 (sub K (b i) (b' i))) :
    ∀ i, i < N → Div K (castN K (k + 2)) 1 (sub K (wmul hp K a b i) (wmul hp K a' b' i)) :=
  ghost_cong K k hp hq _ _ N (fun m hm => by
    rw [wghost_mul, wghost_mul]
    exact div_sub_mul K _ _ _ _ _ _ (ghost_of_cong K k hp a a' m (fun i hi => ha i (Nat.lt_of_lt_of_le hi hm)))
      (ghost_of_cong K k hp b b' m (fun i hi => hb i (Nat.lt_of_lt_of_le hi hm))))

end LibWittGhostCong

#print axioms LibWittGhostCong.ghost_of_cong
#print axioms LibWittGhostCong.cong_iff_ghost
#print axioms LibWittGhostCong.div_sub_add
#print axioms LibWittGhostCong.div_sub_mul
#print axioms LibWittGhostCong.wadd_cong
#print axioms LibWittGhostCong.wmul_cong
