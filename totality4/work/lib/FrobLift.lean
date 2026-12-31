/-
  lib/FrobLift.lean — T46 shared library: the Frobenius lifting congruence behind the integrality of Witt
  polynomials (agent1 LGL P2d, Dwork's lemma). In any commutative ring, with p = k + 1 prime (k ≥ 1) and q = p·1:
    a ≡ b (mod q^m), m ≥ 1  ⇒  a^p ≡ b^p (mod q^(m+1)).
    Div m x               x ∈ q^m R (∃ t, x = q^m t); closed under +, 0, multiplication, finite sums
    pw_mul_dist           (x y)^n = x^n y^n
    frob_lift             (q^m t + b)^p − b^p ∈ q^(m+1) R   (m ≥ 1)
    frob_congr            a − b ∈ q^m R ⇒ a^p − b^p ∈ q^(m+1) R
    frob_iter             a − b ∈ q R ⇒ a^(p^n) − b^(p^n) ∈ q^(n+1) R
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Fermat
import lib.Euler
import lib.Frob

namespace LibFrobLift
open DetChain LibRing LibSum LibBinom LibZp LibFermat

variable {R : Type} (K : CRing R)

/-- x lies in q^m R. -/
def Div (q : R) (m : Nat) (x : R) : Prop := ∃ t, x = K.mul (pw K q m) t

theorem div_zero (q : R) (m : Nat) : Div K q m K.zero := ⟨K.zero, by lib_ring⟩

theorem div_add (q : R) (m : Nat) {x y : R} (hx : Div K q m x) (hy : Div K q m y) : Div K q m (K.add x y) := by
  obtain ⟨s, hs⟩ := hx; obtain ⟨t, ht⟩ := hy
  exact ⟨K.add s t, by rw [hs, ht]; lib_ring⟩

theorem div_mul (q : R) (m : Nat) {x : R} (hx : Div K q m x) (y : R) : Div K q m (K.mul x y) := by
  obtain ⟨s, hs⟩ := hx
  exact ⟨K.mul s y, by rw [hs]; lib_ring⟩

theorem div_sum_rng (q : R) (m : Nat) (f : Nat → R) : ∀ n, (∀ j, j < n → Div K q m (f j)) →
    Div K q m (sum (toSemi K) f (rng n))
  | 0, _ => div_zero K q m
  | n + 1, h => by
    rw [sum_rng_succ]
    exact div_add K q m (div_sum_rng q m f n (fun j hj => h j (Nat.lt_succ_of_lt hj))) (h n (Nat.lt_succ_self n))

theorem pw_mul_dist (x y : R) : ∀ n, pw K (K.mul x y) n = K.mul (pw K x n) (pw K y n)
  | 0 => by show K.one = K.mul K.one K.one; lib_ring
  | n + 1 => by
    show K.mul (pw K (K.mul x y) n) (K.mul x y) = K.mul (K.mul (pw K x n) x) (K.mul (pw K y n) y)
    rw [pw_mul_dist x y n]; lib_ring

theorem pw_succ' (x : R) (n : Nat) : pw K x (n + 1) = K.mul (pw K x n) x := rfl

/-- **Frobenius lifting.** -/
theorem frob_lift (k : Nat) (hp : Prime1 (k + 1)) (m : Nat) (t b : R) :
    Div K (castN K (k + 2)) (m + 2)
      (sub K (pw K (K.add (K.mul (pw K (castN K (k + 2)) (m + 1)) t) b) (k + 2)) (pw K b (k + 2))) := by
  let q := castN K (k + 2)
  let a := K.mul (pw K q (m + 1)) t
  show Div K q (m + 2) (sub K (pw K (K.add a b) (k + 2)) (pw K b (k + 2)))
  rw [binom K a b (k + 2), show k + 2 + 1 = 1 + (k + 2) by lib_nat, sum_rng_add, sum_rng_one,
    sum_rng_succ (toSemi K) _ (k + 1)]
  have h0 : T K a b (k + 2) 0 = pw K b (k + 2) := by
    show K.mul (castN K (C (k + 2) 0)) (K.mul K.one (pw K b ((k + 2) - 0))) = pw K b (k + 2)
    rw [C_zero_right]
    show K.mul (K.add K.one K.zero) (K.mul K.one (pw K b (k + 2))) = pw K b (k + 2)
    lib_ring
  have hmid : Div K q (m + 2) (sum (toSemi K) (fun j => T K a b (k + 2) (1 + j)) (rng (k + 1))) := by
    refine div_sum_rng K q (m + 2) _ (k + 1) (fun j hj => ?_)
    obtain ⟨e, he⟩ := prime_dvd_C (k + 1) hp j hj
    show Div K q (m + 2) (K.mul (castN K (C (k + 2) (1 + j))) (K.mul (pw K a (1 + j)) (pw K b ((k + 2) - (1 + j)))))
    rw [show 1 + j = j + 1 by lib_nat, he, LibFrob.castN_mul, pw_succ']
    refine ⟨K.mul (castN K e) (K.mul (K.mul (pw K a j) t) (pw K b ((k + 2) - (j + 1)))), ?_⟩
    show _ = K.mul (K.mul (K.mul (pw K q m) q) q) _
    show K.mul (K.mul q (castN K e)) (K.mul (K.mul (pw K a j) (K.mul (K.mul (pw K q m) q) t)) (pw K b ((k + 2) - (j + 1))))
      = K.mul (K.mul (K.mul (pw K q m) q) q) (K.mul (castN K e) (K.mul (K.mul (pw K a j) t) (pw K b ((k + 2) - (j + 1)))))
    lib_ring
  have htop : Div K q (m + 2) (T K a b (k + 2) (1 + (k + 1))) := by
    show Div K q (m + 2) (K.mul (castN K (C (k + 2) (1 + (k + 1)))) (K.mul (pw K a (1 + (k + 1))) (pw K b ((k + 2) - (1 + (k + 1))))))
    rw [show 1 + (k + 1) = k + 2 by lib_nat, C_self, pw_succ', pw_succ']
    refine ⟨K.mul (K.mul (pw K q m) (K.mul t t)) (K.mul (pw K a k) (pw K b ((k + 2) - (k + 2)))), ?_⟩
    show K.mul (K.add K.one K.zero) (K.mul (K.mul (K.mul (pw K a k) a) a) (pw K b ((k + 2) - (k + 2))))
      = K.mul (K.mul (K.mul (pw K q m) q) q) _
    show K.mul (K.add K.one K.zero) (K.mul (K.mul (K.mul (pw K a k) (K.mul (K.mul (pw K q m) q) t))
        (K.mul (K.mul (pw K q m) q) t)) (pw K b ((k + 2) - (k + 2))))
      = K.mul (K.mul (K.mul (pw K q m) q) q) (K.mul (K.mul (pw K q m) (K.mul t t)) (K.mul (pw K a k) (pw K b ((k + 2) - (k + 2)))))
    lib_ring
  obtain ⟨u, hu⟩ := div_add K q (m + 2) hmid htop
  refine ⟨u, ?_⟩
  rw [h0]
  show sub K (K.add (pw K b (k + 2)) (K.add (sum (toSemi K) (fun j => T K a b (k + 2) (1 + j)) (rng (k + 1)))
      (T K a b (k + 2) (1 + (k + 1))))) (pw K b (k + 2)) = _
  rw [← hu]; unfold sub; lib_ring

theorem frob_congr (k : Nat) (hp : Prime1 (k + 1)) (m : Nat) (a b : R)
    (h : Div K (castN K (k + 2)) (m + 1) (sub K a b)) :
    Div K (castN K (k + 2)) (m + 2) (sub K (pw K a (k + 2)) (pw K b (k + 2))) := by
  obtain ⟨t, ht⟩ := h
  have ha : a = K.add (K.mul (pw K (castN K (k + 2)) (m + 1)) t) b := by
    rw [← ht]; unfold sub; lib_ring
  rw [ha]; exact frob_lift K k hp m t b

/-- **iterated**: a ≡ b mod q ⇒ a^(p^n) ≡ b^(p^n) mod q^(n+1). -/
theorem frob_iter (k : Nat) (hp : Prime1 (k + 1)) (a b : R) (h : Div K (castN K (k + 2)) 1 (sub K a b)) :
    ∀ n, Div K (castN K (k + 2)) (n + 1) (sub K (pw K a (Nat.pow (k + 2) n)) (pw K b (Nat.pow (k + 2) n)))
  | 0 => by
    show Div K _ 1 (sub K (pw K a 1) (pw K b 1))
    obtain ⟨t, ht⟩ := h
    exact ⟨t, by rw [← ht]; show sub K (K.mul K.one a) (K.mul K.one b) = sub K a b; unfold sub; lib_ring⟩
  | n + 1 => by
    have ih := frob_iter k hp a b h n
    have e : ∀ x : R, pw K x (Nat.pow (k + 2) (n + 1)) = pw K (pw K x (Nat.pow (k + 2) n)) (k + 2) := by
      intro x
      show pw K x (Nat.pow (k + 2) n * (k + 2)) = _
      exact LibEuler.pw_mul_r K x _ (k + 2)
    rw [e a, e b]
    exact frob_congr K k hp n _ _ ih

end LibFrobLift

#print axioms LibFrobLift.div_zero
#print axioms LibFrobLift.div_add
#print axioms LibFrobLift.div_mul
#print axioms LibFrobLift.div_sum_rng
#print axioms LibFrobLift.pw_mul_dist
#print axioms LibFrobLift.frob_lift
#print axioms LibFrobLift.frob_congr
#print axioms LibFrobLift.frob_iter

#print axioms LibFrobLift.pw_succ'
