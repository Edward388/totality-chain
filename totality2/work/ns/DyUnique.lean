/-
  ns/DyUnique.lean — T37 cycle 783 (goal G494 = G490b): uniqueness of one Crank–Nicolson step of the dyadic model
  for small h, over any ordered ring without zero divisors (ℚ included). If a', b' both solve the step from a
  (modes 1..N, a(0) = 0, zero beyond N), the midpoints s = a' + a, r = b' + a have coefficient bounds
  (c_n(s_n + r_n))², (c_{n+1}s_{n+2})², (c_{n+1}r_{n+1})² ≤ M² (M > 0) and h·3M ≤ 1 − c (c > 0), then a' = b'.

  Lean 4 core plus ns/DyLip (dy_lip_pt), ns/CNUnique (cn_unique), ns/YoungM (pos_cancel), lib/RingTac.
    tele_r       Σ_{n<N} f n + f N = f 0 + Σ_{n<N} f (n+1)
    shift_le     d_0 = 0 ⇒ Σ_{n<N} d_n² ≤ Σ_{n<N} d_{n+1}²;   d_{N+1} = 0 ⇒ Σ_{n<N} d_{n+2}² ≤ Σ_{n<N} d_{n+1}²
    dy_lip       Σ_{n<N} d_{n+1}(dyN(s)_n − dyN(r)_n) ≤ 3M·Σ_{n<N} d_{n+1}²
    dy_unique    the statement
-/
import ns.DyLip
import ns.CNUnique

namespace DyUnique
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge YoungM DyLip CNUnique GoodModesQ RatModel

section Gen
variable {R : Type} (K : CRing R)

theorem tele_r (f : Nat → R) : ∀ N, K.add (sumN K f N) (f N) = K.add (f 0) (sumN K (fun n => f (n + 1)) N)
  | 0 => by show K.add K.zero (f 0) = K.add (f 0) K.zero; lib_ring
  | N + 1 => by
    show K.add (K.add (sumN K f N) (f N)) (f (N + 1)) = K.add (f 0) (K.add (sumN K (fun n => f (n + 1)) N) (f (N + 1)))
    rw [tele_r f N]; lib_ring

variable (O : OrdR K)
include O

theorem shift_lo (d : Nat → R) (h0 : d 0 = K.zero) (N : Nat) :
    Le K O.toCone (sumN K (fun n => K.mul (d n) (d n)) N) (sumN K (fun n => K.mul (d (n + 1)) (d (n + 1))) N) := by
  have t : K.add (sumN K (fun n => K.mul (d n) (d n)) N) (K.mul (d N) (d N))
      = K.add (K.mul (d 0) (d 0)) (sumN K (fun n => K.mul (d (n + 1)) (d (n + 1))) N) :=
    tele_r K (fun n => K.mul (d n) (d n)) N
  rw [h0] at t
  exact ⟨_, O.nn_sq (d N), t.trans (by lib_ring)⟩

theorem shift_hi (d : Nat → R) (N : Nat) (hN : d (N + 1) = K.zero) :
    Le K O.toCone (sumN K (fun n => K.mul (d (n + 2)) (d (n + 2))) N) (sumN K (fun n => K.mul (d (n + 1)) (d (n + 1))) N) := by
  have t : K.add (sumN K (fun n => K.mul (d (n + 1)) (d (n + 1))) N) (K.mul (d (N + 1)) (d (N + 1)))
      = K.add (K.mul (d 1) (d 1)) (sumN K (fun n => K.mul (d (n + 2)) (d (n + 2))) N) :=
    tele_r K (fun n => K.mul (d (n + 1)) (d (n + 1))) N
  rw [hN] at t
  exact ⟨_, O.nn_sq (d 1), (show K.add (sumN K (fun n => K.mul (d (n + 2)) (d (n + 2))) N) (K.mul (d 1) (d 1))
      = K.add (K.mul (d 1) (d 1)) (sumN K (fun n => K.mul (d (n + 2)) (d (n + 2))) N) by lib_ring).trans
    (t.symm.trans (by lib_ring))⟩

theorem dy_lip (c s r : Nat → R) (N : Nat) (M : R) (hM : O.nn M) (hM0 : M ≠ K.zero) (h10 : K.one ≠ K.zero)
    (hd0 : K.add (s 0) (K.neg (r 0)) = K.zero) (hdN : K.add (s (N + 1)) (K.neg (r (N + 1))) = K.zero)
    (h1 : ∀ n, Le K O.toCone (K.mul (K.mul (c n) (K.add (s n) (r n))) (K.mul (c n) (K.add (s n) (r n)))) (K.mul M M))
    (h2 : ∀ n, Le K O.toCone (K.mul (K.mul (c (n + 1)) (s (n + 2))) (K.mul (c (n + 1)) (s (n + 2)))) (K.mul M M))
    (h3 : ∀ n, Le K O.toCone (K.mul (K.mul (c (n + 1)) (r (n + 1))) (K.mul (c (n + 1)) (r (n + 1)))) (K.mul M M)) :
    Le K O.toCone
      (sumN K (fun n => K.mul (K.add (s (n + 1)) (K.neg (r (n + 1)))) (K.add (dyN K c s n) (K.neg (dyN K c r n)))) N)
      (K.mul (K.add K.one (K.add K.one K.one)) (K.mul M
        (sumN K (fun n => K.mul (K.add (s (n + 1)) (K.neg (r (n + 1)))) (K.add (s (n + 1)) (K.neg (r (n + 1))))) N))) := by
  let d : Nat → R := fun n => K.add (s n) (K.neg (r n))
  let q : Nat → R := fun n => K.mul (d n) (d n)
  show Le K O.toCone (sumN K (fun n => K.mul (d (n + 1)) (K.add (dyN K c s n) (K.neg (dyN K c r n)))) N)
    (K.mul (K.add K.one (K.add K.one K.one)) (K.mul M (sumN K (fun n => q (n + 1)) N)))
  have pt := fun n => dy_lip_pt K O c s r n M hM hM0 (h1 n) (h2 n) (h3 n)
  have sm := sum_le K O.toCone _ _ pt N
  -- Σ 2·d(n+1)ΔN ≤ M(A + 4B + C) ≤ 6M·B
  have hA := shift_lo K O d hd0 N
  have hC := shift_hi K O d N hdN
  -- rewrite both sums as linear combinations
  have eL : sumN K (fun n => K.mul (K.add K.one K.one) (K.mul (d (n + 1)) (K.add (dyN K c s n) (K.neg (dyN K c r n))))) N
      = K.mul (K.add K.one K.one) (sumN K (fun n => K.mul (d (n + 1)) (K.add (dyN K c s n) (K.neg (dyN K c r n)))) N) :=
    sumN_mul_left K _ _ N
  have eR : ∀ N', sumN K (fun n => K.add (K.add (K.mul M (K.add (q n) (q (n + 1)))) (K.mul M (K.add (q (n + 1)) (q (n + 1)))))
        (K.mul M (K.add (q (n + 1)) (q (n + 2))))) N'
      = K.mul M (K.add (K.add (sumN K q N') (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (sumN K (fun n => q (n + 1)) N')))
          (sumN K (fun n => q (n + 2)) N')) := by
    intro N'
    induction N' with
    | zero => show K.zero = K.mul M (K.add (K.add K.zero (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) K.zero)) K.zero); lib_ring
    | succ N' ih =>
      show K.add (sumN K (fun n => K.add (K.add (K.mul M (K.add (q n) (q (n + 1)))) (K.mul M (K.add (q (n + 1)) (q (n + 1)))))
          (K.mul M (K.add (q (n + 1)) (q (n + 2))))) N')
        (K.add (K.add (K.mul M (K.add (q N') (q (N' + 1)))) (K.mul M (K.add (q (N' + 1)) (q (N' + 1)))))
          (K.mul M (K.add (q (N' + 1)) (q (N' + 2))))) = K.mul M (K.add (K.add (K.add (sumN K q N') (q N'))
        (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add (sumN K (fun n => q (n + 1)) N') (q (N' + 1)))))
        (K.add (sumN K (fun n => q (n + 2)) N') (q (N' + 2))))
      rw [ih]; lib_ring
  have sm' := sm
  rw [eL, eR] at sm'
  -- bound A + 4B + C ≤ 6B
  have hAB : Le K O.toCone (K.add (K.add (sumN K q N) (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (sumN K (fun n => q (n + 1)) N)))
      (sumN K (fun n => q (n + 2)) N))
      (K.mul (K.add (K.add K.one (K.add K.one K.one)) (K.add K.one (K.add K.one K.one))) (sumN K (fun n => q (n + 1)) N)) := by
    have := le_add' K O.toCone _ _ _ _ (le_add' K O.toCone _ _ _ _ hA (le_refl' K O.toCone
      (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (sumN K (fun n => q (n + 1)) N)))) hC
    have e6 : K.add (K.add (sumN K (fun n => q (n + 1)) N) (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (sumN K (fun n => q (n + 1)) N)))
        (sumN K (fun n => q (n + 1)) N)
        = K.mul (K.add (K.add K.one (K.add K.one K.one)) (K.add K.one (K.add K.one K.one))) (sumN K (fun n => q (n + 1)) N) := by lib_ring
    rw [e6] at this; exact this
  have l2 := le_trans' K O.toCone _ _ _ sm' (le_mul_nn K O.toCone M _ _ hM hAB)
  -- 2·S ≤ 2·(3·(M·B))  ⇒  S ≤ 3·(M·B)
  have h2ne : K.add K.one K.one ≠ K.zero := ne_of_one_add K O h10 K.one (nn_one' K O.toCone)
  have l3 : Le K O.toCone (K.mul (K.add K.one K.one) (sumN K (fun n => K.mul (d (n + 1)) (K.add (dyN K c s n) (K.neg (dyN K c r n)))) N))
      (K.mul (K.add K.one K.one) (K.mul (K.add K.one (K.add K.one K.one)) (K.mul M (sumN K (fun n => q (n + 1)) N)))) := by
    have e : K.mul M (K.mul (K.add (K.add K.one (K.add K.one K.one)) (K.add K.one (K.add K.one K.one))) (sumN K (fun n => q (n + 1)) N))
        = K.mul (K.add K.one K.one) (K.mul (K.add K.one (K.add K.one K.one)) (K.mul M (sumN K (fun n => q (n + 1)) N))) := by lib_ring
    rw [← e]; exact l2
  cases l3 with
  | intro e he =>
    have he2 : e = K.mul (K.add K.one K.one) (K.add (K.mul (K.add K.one (K.add K.one K.one)) (K.mul M (sumN K (fun n => q (n + 1)) N)))
        (K.neg (sumN K (fun n => K.mul (d (n + 1)) (K.add (dyN K c s n) (K.neg (dyN K c r n)))) N))) := by
      have : e = K.add (K.add (K.mul (K.add K.one K.one) (sumN K (fun n => K.mul (d (n + 1)) (K.add (dyN K c s n) (K.neg (dyN K c r n)))) N)) e)
          (K.neg (K.mul (K.add K.one K.one) (sumN K (fun n => K.mul (d (n + 1)) (K.add (dyN K c s n) (K.neg (dyN K c r n)))) N))) := by lib_ring
      rw [this, he.2]; lib_ring
    have hnn := pos_cancel K O (K.add K.one K.one) _ (O.nn_add _ _ (nn_one' K O.toCone) (nn_one' K O.toCone)) h2ne
      (by rw [← he2]; exact he.1)
    exact ⟨_, hnn, by lib_ring⟩

omit O in
theorem sumN_ext_g (f g : Nat → R) : ∀ N, (∀ n, n < N → f n = g n) → sumN K f N = sumN K g N
  | 0, _ => rfl
  | N + 1, h => by
    show K.add (sumN K f N) (f N) = K.add (sumN K g N) (g N)
    rw [sumN_ext_g f g N (fun n hn => h n (Nat.lt_succ_of_lt hn)), h N (Nat.lt_succ_self N)]

theorem dy_unique (c k : Nat → R) (a a' b' : Nat → R) (h nu M cc : R) (N : Nat)
    (hh : O.nn h) (hnu : O.nn nu) (hk : ∀ n, O.nn (k n)) (hM : O.nn M) (hM0 : M ≠ K.zero)
    (hcc : O.nn cc) (hcc0 : cc ≠ K.zero) (h10 : K.one ≠ K.zero)
    (a0' : a' 0 = K.zero) (b0' : b' 0 = K.zero) (aN' : a' (N + 1) = K.zero) (bN' : b' (N + 1) = K.zero)
    (s1 : ∀ n, K.add (a' (n + 1)) (K.neg (a (n + 1))) = K.mul h (K.add (K.neg (K.mul nu (K.mul (k (n + 1))
      (K.add (a' (n + 1)) (a (n + 1)))))) (dyN K c (fun i => K.add (a' i) (a i)) n)))
    (s2 : ∀ n, K.add (b' (n + 1)) (K.neg (a (n + 1))) = K.mul h (K.add (K.neg (K.mul nu (K.mul (k (n + 1))
      (K.add (b' (n + 1)) (a (n + 1)))))) (dyN K c (fun i => K.add (b' i) (a i)) n)))
    (h1 : ∀ n, Le K O.toCone (K.mul (K.mul (c n) (K.add (K.add (a' n) (a n)) (K.add (b' n) (a n))))
      (K.mul (c n) (K.add (K.add (a' n) (a n)) (K.add (b' n) (a n))))) (K.mul M M))
    (h2 : ∀ n, Le K O.toCone (K.mul (K.mul (c (n + 1)) (K.add (a' (n + 2)) (a (n + 2))))
      (K.mul (c (n + 1)) (K.add (a' (n + 2)) (a (n + 2))))) (K.mul M M))
    (h3 : ∀ n, Le K O.toCone (K.mul (K.mul (c (n + 1)) (K.add (b' (n + 1)) (a (n + 1))))
      (K.mul (c (n + 1)) (K.add (b' (n + 1)) (a (n + 1))))) (K.mul M M))
    (small : Le K O.toCone (K.mul h (K.mul (K.add K.one (K.add K.one K.one)) M)) (K.add K.one (K.neg cc))) :
    ∀ n, n < N → a' (n + 1) = b' (n + 1) := by
  let sA : Nat → R := fun i => K.add (a' i) (a i)
  let sB : Nat → R := fun i => K.add (b' i) (a i)
  have lp := dy_lip K O c sA sB N M hM hM0 h10
    (by show K.add (K.add (a' 0) (a 0)) (K.neg (K.add (b' 0) (a 0))) = K.zero; rw [a0', b0']; lib_ring)
    (by show K.add (K.add (a' (N + 1)) (a (N + 1))) (K.neg (K.add (b' (N + 1)) (a (N + 1)))) = K.zero
        rw [aN', bN']; lib_ring) h1 h2 h3
  have e1 := sumN_ext_g K (fun n => K.mul (K.add (sA (n + 1)) (K.neg (sB (n + 1)))) (K.add (dyN K c sA n) (K.neg (dyN K c sB n))))
    (fun n => K.mul (K.add (a' (n + 1)) (K.neg (b' (n + 1)))) (K.add (dyN K c sA n) (K.neg (dyN K c sB n)))) N
    (fun n _ => by show K.mul (K.add (K.add (a' (n + 1)) (a (n + 1))) (K.neg (K.add (b' (n + 1)) (a (n + 1))))) _ = _; lib_ring)
  have e2 := sumN_ext_g K (fun n => K.mul (K.add (sA (n + 1)) (K.neg (sB (n + 1)))) (K.add (sA (n + 1)) (K.neg (sB (n + 1)))))
    (fun n => K.mul (K.add (a' (n + 1)) (K.neg (b' (n + 1)))) (K.add (a' (n + 1)) (K.neg (b' (n + 1))))) N
    (fun n _ => by
      show K.mul (K.add (K.add (a' (n + 1)) (a (n + 1))) (K.neg (K.add (b' (n + 1)) (a (n + 1)))))
        (K.add (K.add (a' (n + 1)) (a (n + 1))) (K.neg (K.add (b' (n + 1)) (a (n + 1))))) = _; lib_ring)
  rw [e1, e2] at lp
  have lp' : Le K O.toCone (sumN K (fun n => K.mul (K.add (a' (n + 1)) (K.neg (b' (n + 1))))
      (K.add (dyN K c sA n) (K.neg (dyN K c sB n)))) N)
      (K.mul (K.mul (K.add K.one (K.add K.one K.one)) M)
        (sumN K (fun n => K.mul (K.add (a' (n + 1)) (K.neg (b' (n + 1)))) (K.add (a' (n + 1)) (K.neg (b' (n + 1))))) N)) := by
    rw [show K.mul (K.mul (K.add K.one (K.add K.one K.one)) M)
        (sumN K (fun n => K.mul (K.add (a' (n + 1)) (K.neg (b' (n + 1)))) (K.add (a' (n + 1)) (K.neg (b' (n + 1))))) N)
      = K.mul (K.add K.one (K.add K.one K.one)) (K.mul M
        (sumN K (fun n => K.mul (K.add (a' (n + 1)) (K.neg (b' (n + 1)))) (K.add (a' (n + 1)) (K.neg (b' (n + 1))))) N)) by lib_ring]
    exact lp
  exact cn_unique K O (fun n => a (n + 1)) (fun n => a' (n + 1)) (fun n => b' (n + 1)) (fun n => k (n + 1))
    (fun n => dyN K c sA n) (fun n => dyN K c sB n) h nu (K.mul (K.add K.one (K.add K.one K.one)) M) cc N
    hh hnu (fun n => hk (n + 1)) hcc hcc0 s1 s2 lp' small

end Gen

end DyUnique

#print axioms DyUnique.tele_r
#print axioms DyUnique.shift_lo
#print axioms DyUnique.shift_hi
#print axioms DyUnique.dy_lip
#print axioms DyUnique.sumN_ext_g
#print axioms DyUnique.dy_unique
