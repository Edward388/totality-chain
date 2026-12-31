/-
  lib/FinFourier.lean — T46 shared library, cycle 353 (G29): finite Fourier transform.

  Integral domain L, ζ of order N (IsOrd), ζ ζ' = 1:
    sum_pw         Σ_{k<N} z^k = gS z N
    pw_ne_zero     ζ^k ≠ 0
    pw_inj_lt      k, m < N, ζ^k = ζ^m ⇒ k = m
    orth           k, m < N:  Σ_{j<N} (ζ^k ζ'^m)^j = [k = m]·N
    inversion      m < N:  Σ_{j<N} f̂(j) ζ'^{jm} = N f(m),   f̂(j) = Σ_{k<N} f(k) ζ^{jk}
  (Momentum space of lattice gauge theory, foundation for Gauss sum computations.)
  Lean 4 core only, no axioms.
-/
import lib.ShermanMorrison

namespace LibFinFourier
open DetChain LibRing LibSum LibSemi LibLegSum LibOrd LibCharOrth

variable {L : Type} (K : CRing L)

theorem sum_pw (z : L) : ∀ N, sum (toSemi K) (fun k => pw K z k) (rng N) = gS K z N
  | 0 => rfl
  | N + 1 => by
    rw [LibDetRankOne.sum_snoc, sum_pw z N]
    show _ = K.add (pw K z N) (gS K z N); lib_ring

theorem pw_one : ∀ k, pw K K.one k = K.one
  | 0 => rfl
  | k + 1 => by show K.mul (pw K K.one k) K.one = K.one; rw [pw_one k]; lib_ring

theorem pw_add_r (z : L) (a : Nat) : ∀ d, pw K z (a + d) = K.mul (pw K z a) (pw K z d)
  | 0 => by show pw K z a = K.mul (pw K z a) K.one; lib_ring
  | d + 1 => by
    show K.mul (pw K z (a + d)) z = K.mul (pw K z a) (K.mul (pw K z d) z)
    rw [pw_add_r z a d]; lib_ring

variable (hK : NoZD K) (h10 : K.one ≠ K.zero) {N : Nat} {ζ ζ' : L} (hz : IsOrd (toSemi K) ζ N) (hzz : K.mul ζ ζ' = K.one)

include h10 hzz in
theorem pw_ne_zero (k : Nat) : pw K ζ k ≠ K.zero := fun e => h10 (by
  rw [← pw_one K k, ← hzz, LibCentralBinom2.pw_mul, e]; lib_ring)

include hK h10 hz hzz in
theorem pw_inj_lt {k m : Nat} (hk : k < N) (hm : m < N) (e : pw K ζ k = pw K ζ m) : k = m := by
  have key : ∀ a b, a < b → b < N → pw K ζ a = pw K ζ b → False := by
    intro a b hab hb eab
    obtain ⟨d, hd⟩ := LibNatSub.le_ex (Nat.le_of_lt hab)
    have hd0 : 0 < d := by
      cases d with
      | zero => rw [Nat.add_zero] at hd; exact absurd hab (by rw [hd]; exact Nat.lt_irrefl a)
      | succ d => exact Nat.zero_lt_succ d
    have hdN : d < N := Nat.lt_of_le_of_lt (by rw [hd]; exact Nat.le_add_left d a) hb
    have e2 : K.mul (pw K ζ a) (K.add (pw K ζ d) (K.neg K.one)) = K.zero := by
      have : pw K ζ b = K.mul (pw K ζ a) (pw K ζ d) := by rw [hd]; exact pw_add_r K ζ a d
      calc K.mul (pw K ζ a) (K.add (pw K ζ d) (K.neg K.one)) = K.add (K.mul (pw K ζ a) (pw K ζ d)) (K.neg (pw K ζ a)) := by lib_ring
        _ = K.zero := by rw [← this, ← eab]; lib_ring
    cases hK _ _ e2 with
    | inl h => exact pw_ne_zero K h10 hzz a h
    | inr h =>
      apply hz.2.2 d hd0 hdN
      rw [LibCharFF.pw_eq' K]
      calc pw K ζ d = K.add (K.add (pw K ζ d) (K.neg K.one)) K.one := by lib_ring
        _ = K.one := by rw [h]; lib_ring
  cases Nat.lt_trichotomy k m with
  | inl h => exact absurd (key k m h hm e) id
  | inr h =>
    cases h with
    | inl h => exact h
    | inr h => exact absurd (key m k h hk e.symm) id

include hK h10 hz hzz in
/-- **Σ_{j<N} (ζ^k ζ'^m)^j = [k = m]·N.** -/
theorem orth {k m : Nat} (hk : k < N) (hm : m < N) :
    sum (toSemi K) (fun j => pw K (K.mul (pw K ζ k) (pw K ζ' m)) j) (rng N)
      = K.mul (indK (toSemi K) (decide (k = m))) (castN K N) := by
  rw [sum_pw]
  have hzN : pw K ζ N = K.one := (LibCharFF.pw_eq' K ζ N).symm.trans hz.2.1
  have hz'N : pw K ζ' N = K.one := by
    calc pw K ζ' N = K.mul (pw K ζ N) (pw K ζ' N) := by rw [hzN]; lib_ring
      _ = pw K (K.mul ζ ζ') N := (LibCentralBinom2.pw_mul K ζ ζ' N).symm
      _ = K.one := by rw [hzz]; exact pw_one K N
  cases Nat.decEq k m with
  | isTrue e =>
    rw [e, decide_eq_true rfl, ← LibCentralBinom2.pw_mul, hzz, pw_one, LibCharCount.gS_one]
    show _ = K.mul K.one _; lib_ring
  | isFalse e =>
    rw [decide_eq_false e]
    show _ = K.mul K.zero _
    rw [show K.mul K.zero (castN K N) = K.zero by lib_ring]
    apply gS_zero K hK
    · rw [LibCentralBinom2.pw_mul, LibCharFF.pw_swap K ζ k N, LibCharFF.pw_swap K ζ' m N, hzN, hz'N, pw_one, pw_one]; lib_ring
    · intro h1
      apply e
      apply pw_inj_lt K hK h10 hz hzz hk hm
      calc pw K ζ k = K.mul (K.mul (pw K ζ k) (pw K ζ' m)) (pw K ζ m) := by
            rw [show K.mul (K.mul (pw K ζ k) (pw K ζ' m)) (pw K ζ m) = K.mul (pw K ζ k) (pw K (K.mul ζ ζ') m) by
              rw [LibCentralBinom2.pw_mul]; lib_ring, hzz, pw_one]; lib_ring
        _ = pw K ζ m := by rw [h1]; lib_ring

include hK h10 hz hzz in
/-- **Inverse transform: Σ_{j<N} f̂(j) (ζ'^j)^m = N f(m).** -/
theorem inversion (f : Nat → L) {m : Nat} (hm : m < N) :
    sum (toSemi K) (fun j => K.mul (sum (toSemi K) (fun k => K.mul (f k) (pw K (pw K ζ j) k)) (rng N)) (pw K (pw K ζ' j) m)) (rng N)
      = K.mul (castN K N) (f m) := by
  have e1 : ∀ j, K.mul (sum (toSemi K) (fun k => K.mul (f k) (pw K (pw K ζ j) k)) (rng N)) (pw K (pw K ζ' j) m)
      = sum (toSemi K) (fun k => K.mul (f k) (pw K (K.mul (pw K ζ k) (pw K ζ' m)) j)) (rng N) := by
    intro j
    refine Eq.trans (sum_mul (toSemi K) _ _ _) ?_
    apply sum_ext (toSemi K); intro k
    show K.mul (K.mul (f k) (pw K (pw K ζ j) k)) (pw K (pw K ζ' j) m) = _
    rw [LibCentralBinom2.pw_mul, LibCharFF.pw_swap K ζ j k, LibCharFF.pw_swap K ζ' j m]; lib_ring
  rw [sum_ext (toSemi K) _ _ e1, sum_swap (toSemi K)]
  rw [sum_ext_mem (toSemi K) _ (fun k => K.mul (indK (toSemi K) (decide (k = m))) (K.mul (castN K N) (f k))) (rng N) (fun k hk => by
    refine Eq.trans (mul_sum (toSemi K) _ _ _).symm ?_
    show K.mul (f k) _ = _
    rw [orth K hK h10 hz hzz (LibBinom.mem_rng hk) hm]; lib_ring)]
  exact LibDetKernel.pick_rng K N m hm (fun k => K.mul (castN K N) (f k))

end LibFinFourier

#print axioms LibFinFourier.sum_pw
#print axioms LibFinFourier.pw_inj_lt
#print axioms LibFinFourier.orth
#print axioms LibFinFourier.inversion

#print axioms LibFinFourier.pw_one
#print axioms LibFinFourier.pw_add_r
#print axioms LibFinFourier.pw_ne_zero
