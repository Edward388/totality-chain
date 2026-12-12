/-
  ns/TeleCS.lean — T37 cycle 1796 (goal G856b): comparing two time-integrated scheme equations (SchemeTele), over
  an ordered commutative ring.
    tsum_eq    Σ_{t<n} f_t (SchemeTele.tsum) = the list sum over [n−1, …, 0]
    tsum_cs    (Σ_{t<n} h·f_t)² ≤ (n·h)·Σ_{t<n} h·f_t²                     (SumCS.cs_sum with a = h, b = f)
    sq3        (x + y + z)² ≤ 3(x² + y² + z²)
    tele_diff  for x_n = x_0 + Σ h(N_t − c·x_{t+1}) and x'_n likewise (same c = νw):
               (x_n − x'_n)² ≤ 3[(x_0 − x'_0)² + (n·h)·Σ h(N_t − N'_t)² + c²·(n·h)·Σ h(x_{t+1} − x'_{t+1})²]
  so on [0, T] (nh = T) the coefficient difference is controlled by the initial difference and the L²-in-time
  differences of the forces and coefficients: the integral equation passes to the limit once these converge.
  Lean 4 core plus ns/SchemeTele, ns/SumCS.
-/
import ns.SchemeTele
import ns.SumCS
import ns.DyadicLarge

namespace TeleCS
open DetChain NSChain DyadicSmallGlobal DyadicLarge LibRing EnstStep SchemeTele

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

def tl : Nat → List Nat
  | 0 => []
  | n + 1 => n :: tl n

theorem tsum_eq (f : Nat → R) : ∀ n, tsum K f n = lsum K f (tl n)
  | 0 => rfl
  | n + 1 => by
    show K.add (tsum K f n) (f n) = K.add (f n) (lsum K f (tl n))
    rw [tsum_eq f n]; lib_ring

theorem lsum_const (c : R) : ∀ n, lsum K (fun _ => c) (tl n) = K.mul (castN K n) c
  | 0 => by show K.zero = K.mul K.zero c; lib_ring
  | n + 1 => by
    show K.add c (lsum K (fun _ => c) (tl n)) = K.mul (K.add K.one (castN K n)) c
    rw [lsum_const c n]; lib_ring

theorem tsum_cs (h : R) (f : Nat → R) (n : Nat) :
    Le K O.toCone (K.mul (tsum K (fun t => K.mul h (f t)) n) (tsum K (fun t => K.mul h (f t)) n))
      (K.mul (K.mul (castN K n) h) (tsum K (fun t => K.mul h (K.mul (f t) (f t))) n)) := by
  have cs := SumCS.cs_sum K O.toCone (fun _ => h) f (tl n)
  rw [tsum_eq K _ n, tsum_eq K _ n]
  have e1 : lsum K (fun _ => SumCS.sq K h) (tl n) = K.mul (castN K n) (K.mul h h) := lsum_const K (SumCS.sq K h) n
  have e2 : lsum K (fun t => K.mul h (K.mul (f t) (f t))) (tl n) = K.mul h (lsum K (fun t => K.mul (f t) (f t)) (tl n)) :=
    lsum_mul_left K h _ (tl n)
  rw [e2]
  have cs' : Le K O.toCone (K.mul (lsum K (fun t => K.mul h (f t)) (tl n)) (lsum K (fun t => K.mul h (f t)) (tl n)))
      (K.mul (lsum K (fun _ => SumCS.sq K h) (tl n)) (lsum K (fun t => K.mul (f t) (f t)) (tl n))) := cs
  rw [e1] at cs'
  refine le_trans' K O.toCone _ _ _ cs' ⟨K.zero, O.nn_zero, ?_⟩
  generalize lsum K (fun t => K.mul (f t) (f t)) (tl n) = S
  generalize castN K n = c
  lib_ring

theorem sq3 (x y z : R) :
    Le K O.toCone (K.mul (K.add (K.add x y) z) (K.add (K.add x y) z))
      (K.mul (K.add (K.add K.one K.one) K.one) (K.add (K.add (K.mul x x) (K.mul y y)) (K.mul z z))) := by
  refine ⟨K.add (K.add (K.mul (K.add x (K.neg y)) (K.add x (K.neg y))) (K.mul (K.add y (K.neg z)) (K.add y (K.neg z))))
      (K.mul (K.add x (K.neg z)) (K.add x (K.neg z))),
    O.nn_add _ _ (O.nn_add _ _ (O.nn_sq _) (O.nn_sq _)) (O.nn_sq _), ?_⟩
  lib_ring

theorem tele_diff (h c : R) (x x' N N' : Nat → R) (n : Nat)
    (ex : x n = K.add (x 0) (tsum K (fun t => K.mul h (K.add (N t) (K.neg (K.mul c (x (t + 1)))))) n))
    (ex' : x' n = K.add (x' 0) (tsum K (fun t => K.mul h (K.add (N' t) (K.neg (K.mul c (x' (t + 1)))))) n)) :
    Le K O.toCone (K.mul (K.add (x n) (K.neg (x' n))) (K.add (x n) (K.neg (x' n))))
      (K.mul (K.add (K.add K.one K.one) K.one)
        (K.add (K.add (K.mul (K.add (x 0) (K.neg (x' 0))) (K.add (x 0) (K.neg (x' 0))))
          (K.mul (K.mul (castN K n) h) (tsum K (fun t => K.mul h (K.mul (K.add (N t) (K.neg (N' t))) (K.add (N t) (K.neg (N' t))))) n)))
          (K.mul (K.mul c c) (K.mul (K.mul (castN K n) h) (tsum K (fun t => K.mul h
            (K.mul (K.add (x (t + 1)) (K.neg (x' (t + 1)))) (K.add (x (t + 1)) (K.neg (x' (t + 1)))))) n))))) := by
  have three : O.nn (K.add (K.add K.one K.one) K.one) :=
    O.nn_add _ _ (O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)) (RatModel.nn_one' K O.toCone)
  -- the difference as d0 + Σh(ΔN) + (−c)·Σh(Δx)
  have split : ∀ m, K.add (tsum K (fun t => K.mul h (K.add (N t) (K.neg (K.mul c (x (t + 1)))))) m)
      (K.neg (tsum K (fun t => K.mul h (K.add (N' t) (K.neg (K.mul c (x' (t + 1)))))) m))
      = K.add (tsum K (fun t => K.mul h (K.add (N t) (K.neg (N' t)))) m)
        (K.mul (K.neg c) (tsum K (fun t => K.mul h (K.add (x (t + 1)) (K.neg (x' (t + 1))))) m)) := by
    intro m
    induction m with
    | zero => show K.add K.zero (K.neg K.zero) = K.add K.zero (K.mul (K.neg c) K.zero); lib_ring
    | succ m ih =>
      show K.add (K.add (tsum K (fun t => K.mul h (K.add (N t) (K.neg (K.mul c (x (t + 1)))))) m)
          (K.mul h (K.add (N m) (K.neg (K.mul c (x (m + 1)))))))
        (K.neg (K.add (tsum K (fun t => K.mul h (K.add (N' t) (K.neg (K.mul c (x' (t + 1)))))) m)
          (K.mul h (K.add (N' m) (K.neg (K.mul c (x' (m + 1))))))))
        = K.add (K.add (tsum K (fun t => K.mul h (K.add (N t) (K.neg (N' t)))) m) (K.mul h (K.add (N m) (K.neg (N' m)))))
          (K.mul (K.neg c) (K.add (tsum K (fun t => K.mul h (K.add (x (t + 1)) (K.neg (x' (t + 1))))) m)
            (K.mul h (K.add (x (m + 1)) (K.neg (x' (m + 1)))))))
      have e : K.add (K.add (tsum K (fun t => K.mul h (K.add (N t) (K.neg (K.mul c (x (t + 1)))))) m)
          (K.mul h (K.add (N m) (K.neg (K.mul c (x (m + 1)))))))
        (K.neg (K.add (tsum K (fun t => K.mul h (K.add (N' t) (K.neg (K.mul c (x' (t + 1)))))) m)
          (K.mul h (K.add (N' m) (K.neg (K.mul c (x' (m + 1))))))))
        = K.add (K.add (tsum K (fun t => K.mul h (K.add (N t) (K.neg (K.mul c (x (t + 1)))))) m)
          (K.neg (tsum K (fun t => K.mul h (K.add (N' t) (K.neg (K.mul c (x' (t + 1)))))) m)))
          (K.add (K.mul h (K.add (N m) (K.neg (K.mul c (x (m + 1))))))
            (K.neg (K.mul h (K.add (N' m) (K.neg (K.mul c (x' (m + 1)))))))) := by lib_ring
      rw [e, ih]
      generalize tsum K (fun t => K.mul h (K.add (N t) (K.neg (N' t)))) m = A
      generalize tsum K (fun t => K.mul h (K.add (x (t + 1)) (K.neg (x' (t + 1))))) m = B
      lib_ring
  have d : K.add (x n) (K.neg (x' n)) = K.add (K.add (K.add (x 0) (K.neg (x' 0)))
      (tsum K (fun t => K.mul h (K.add (N t) (K.neg (N' t)))) n))
      (K.mul (K.neg c) (tsum K (fun t => K.mul h (K.add (x (t + 1)) (K.neg (x' (t + 1))))) n)) := by
    rw [ex, ex']
    have s := split n
    generalize tsum K (fun t => K.mul h (K.add (N t) (K.neg (K.mul c (x (t + 1)))))) n = P at s ⊢
    generalize tsum K (fun t => K.mul h (K.add (N' t) (K.neg (K.mul c (x' (t + 1)))))) n = P' at s ⊢
    calc K.add (K.add (x 0) P) (K.neg (K.add (x' 0) P')) = K.add (K.add (x 0) (K.neg (x' 0))) (K.add P (K.neg P')) := by lib_ring
      _ = _ := by rw [s]; lib_ring
  rw [d]
  have q := sq3 K O (K.add (x 0) (K.neg (x' 0))) (tsum K (fun t => K.mul h (K.add (N t) (K.neg (N' t)))) n)
    (K.mul (K.neg c) (tsum K (fun t => K.mul h (K.add (x (t + 1)) (K.neg (x' (t + 1))))) n))
  have c1 := tsum_cs K O h (fun t => K.add (N t) (K.neg (N' t))) n
  have c2 := tsum_cs K O h (fun t => K.add (x (t + 1)) (K.neg (x' (t + 1)))) n
  have c2' : Le K O.toCone (K.mul (K.mul (K.neg c) (tsum K (fun t => K.mul h (K.add (x (t + 1)) (K.neg (x' (t + 1))))) n))
      (K.mul (K.neg c) (tsum K (fun t => K.mul h (K.add (x (t + 1)) (K.neg (x' (t + 1))))) n)))
      (K.mul (K.mul c c) (K.mul (K.mul (castN K n) h) (tsum K (fun t => K.mul h
        (K.mul (K.add (x (t + 1)) (K.neg (x' (t + 1)))) (K.add (x (t + 1)) (K.neg (x' (t + 1)))))) n))) := by
    have m := le_mul_nn K O.toCone (K.mul c c) _ _ (O.nn_sq c) c2
    refine le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩ m
    generalize tsum K (fun t => K.mul h (K.add (x (t + 1)) (K.neg (x' (t + 1))))) n = B
    lib_ring
  exact le_trans' K O.toCone _ _ _ q (le_mul_nn K O.toCone _ _ _ three
    (le_add' K O.toCone _ _ _ _ (le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone _) c1) c2'))

end Gen
end TeleCS

#print axioms TeleCS.tsum_eq
#print axioms TeleCS.lsum_const
#print axioms TeleCS.tsum_cs
#print axioms TeleCS.sq3
#print axioms TeleCS.tele_diff
