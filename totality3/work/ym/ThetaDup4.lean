/-
  ym/ThetaDup4 — T45, G78m route (f), part 3b: folding box sums [0, 2N] into one-sided sums.
    fold     Σ_{p ≤ 2N} H p = Σ_{r ≤ N} G r + Σ_{r < N} G (r+1)   when H(N + r) = G r and H(N − 1 − r) = G(r + 1)
    sum_E    Σ_{p ≤ 2N} (−1)^{p+N} y^{2|p−N|²} = T_N(y^{2c²})            (= ϑ₄⁽ᴺ⁾(y²))
    dot_ys   Σ ys = T_N(y^{c²})                                          (= ϑ₄⁽ᴺ⁾(y))
    dot_xs   Σ xs = U_N(y^{c²}) = 1 + 2 Σ_{c=1}^{N} y^{c²}               (= ϑ₃⁽ᴺ⁾(y))
  Lean 4 core only, no axioms.
-/
import ym.ThetaDup3

namespace ThetaDup4

open YMChain LinkIntegral SU2Char HeatPair CgSplit ThetaDup ThetaDup2 ThetaDup3

variable {R : Type} (K : DetChain.CRing R)

theorem sumN_split (F : Nat → R) (a : Nat) : ∀ b,
    QBinom.sumN K F (a + b) = K.add (QBinom.sumN K F a) (QBinom.sumN K (fun i => F (a + i)) b)
  | 0 => by show QBinom.sumN K F a = K.add (QBinom.sumN K F a) K.zero; rw [DetChain.add_zero']
  | b + 1 => by
    show K.add (QBinom.sumN K F (a + b)) (F (a + b))
      = K.add (QBinom.sumN K F a) (K.add (QBinom.sumN K (fun i => F (a + i)) b) (F (a + b)))
    rw [sumN_split F a b]
    generalize QBinom.sumN K F a = A
    generalize QBinom.sumN K (fun i => F (a + i)) b = B
    generalize F (a + b) = C
    lib_ring

/-- reversal: Σ_{i<n} f i = Σ_{j<n} g j when f i = g j for i + j + 1 = n -/
theorem sumN_rev (f g : Nat → R) : ∀ n, (∀ i j, i + j + 1 = n → f i = g j) → QBinom.sumN K f n = QBinom.sumN K g n
  | 0, _ => rfl
  | n + 1, h => by
    rw [ThetaDup2.sumN_front K g n]
    show K.add (QBinom.sumN K f n) (f n) = K.add (g 0) (QBinom.sumN K (fun i => g (i + 1)) n)
    rw [sumN_rev f (fun j => g (j + 1)) n (fun i j hij => h i (j + 1)
        (by rw [show i + (j + 1) + 1 = i + j + 1 + 1 by lib_nat, hij])),
      h n 0 (by lib_nat)]
    exact K.add_comm _ _

theorem dist_right : ∀ N r, dist (N + r) N = r
  | 0, r => by
    rw [Nat.zero_add]
    cases r with
    | zero => rfl
    | succ r => rfl
  | N + 1, r => by
    rw [show N + 1 + r = N + r + 1 by lib_nat]
    exact dist_right N r

theorem dist_left : ∀ i d, dist i (i + d) = d
  | 0, d => Nat.zero_add d
  | i + 1, d => by
    rw [show i + 1 + d = i + d + 1 by lib_nat]
    exact dist_left i d

/-- **folding the box [0, 2N] at its centre** -/
theorem fold (H G : Nat → R) (N : Nat) (hr : ∀ r, H (N + r) = G r) (hl : ∀ i j, i + j + 1 = N → H i = G (j + 1)) :
    QBinom.sumN K H (2 * N + 1) = K.add (QBinom.sumN K G (N + 1)) (QBinom.sumN K (fun r => G (r + 1)) N) := by
  rw [show 2 * N + 1 = N + (N + 1) by lib_nat, sumN_split, sumN_rev K H (fun j => G (j + 1)) N hl,
    QBinom.sumN_ext K (fun i => H (N + i)) G hr (N + 1)]
  exact K.add_comm _ _

theorem tS_fold (g : Nat → R) : ∀ N, AltDiff.tS K g N
    = K.add (QBinom.sumN K (fun r => K.mul (AltDiff.sg K r) (g r)) (N + 1))
        (QBinom.sumN K (fun r => K.mul (AltDiff.sg K (r + 1)) (g (r + 1))) N)
  | 0 => by
    show g 0 = K.add (K.add K.zero (K.mul K.one (g 0))) K.zero
    lib_ring
  | N + 1 => by
    show K.add (AltDiff.tS K g N) (K.mul (AltDiff.two K) (K.mul (AltDiff.sg K (N + 1)) (g (N + 1))))
      = K.add (K.add (QBinom.sumN K (fun r => K.mul (AltDiff.sg K r) (g r)) (N + 1)) (K.mul (AltDiff.sg K (N + 1)) (g (N + 1))))
          (K.add (QBinom.sumN K (fun r => K.mul (AltDiff.sg K (r + 1)) (g (r + 1))) N) (K.mul (AltDiff.sg K (N + 1)) (g (N + 1))))
    rw [tS_fold g N]
    unfold AltDiff.two
    generalize QBinom.sumN K (fun r => K.mul (AltDiff.sg K r) (g r)) (N + 1) = P
    generalize QBinom.sumN K (fun r => K.mul (AltDiff.sg K (r + 1)) (g (r + 1))) N = Q
    generalize K.mul (AltDiff.sg K (N + 1)) (g (N + 1)) = Z
    lib_ring

theorem tU_fold (g : Nat → R) : ∀ N, AltDiff.tU K g N
    = K.add (QBinom.sumN K g (N + 1)) (QBinom.sumN K (fun r => g (r + 1)) N)
  | 0 => by
    show g 0 = K.add (K.add K.zero (g 0)) K.zero
    lib_ring
  | N + 1 => by
    show K.add (AltDiff.tU K g N) (K.mul (AltDiff.two K) (g (N + 1)))
      = K.add (K.add (QBinom.sumN K g (N + 1)) (g (N + 1))) (K.add (QBinom.sumN K (fun r => g (r + 1)) N) (g (N + 1)))
    rw [tU_fold g N]
    unfold AltDiff.two
    generalize QBinom.sumN K g (N + 1) = P
    generalize QBinom.sumN K (fun r => g (r + 1)) N = Q
    generalize g (N + 1) = Z
    lib_ring

/-- sign at mirrored indices: (−1)^{i + (i + d)} = (−1)^d -/
theorem sg_mirror (i d : Nat) : AltDiff.sg K (i + (i + d)) = AltDiff.sg K d := by
  rw [show i + (i + d) = 2 * i + d by lib_nat, sg_add, sg_two, K.one_mul]

/-- **Σ_p E_p = T_N(y^{2c²})** -/
theorem sum_E (y : R) (N : Nat) :
    QBinom.sumN K (E K y N) (2 * N + 1) = AltDiff.tS K (fun c => pwR K y (2 * (c * c))) N :=
  (fold K (E K y N) (fun r => K.mul (AltDiff.sg K r) (pwR K y (2 * (r * r)))) N
    (fun r => by
      show K.mul (AltDiff.sg K (N + r + N)) (pwR K y (2 * (dist (N + r) N * dist (N + r) N))) = _
      rw [dist_right, show N + r + N = N + (N + r) by lib_nat, sg_mirror])
    (fun i j hij => by
      show K.mul (AltDiff.sg K (i + N)) (pwR K y (2 * (dist i N * dist i N))) = _
      rw [← hij, show i + j + 1 = i + (j + 1) by lib_nat, dist_left, sg_mirror])).trans
  (tS_fold K _ N).symm

/-- **Σ ys = T_N(y^{c²})** -/
theorem dot_ys (y : R) (N : Nat) :
    dot K 0 (ys K y N) (fun _ => K.one) = AltDiff.tS K (fun c => pwR K y (c * c)) N := by
  rw [dot_one, leny, ThetaDup3.sumN_ext_lt K _ (fun i => K.mul (AltDiff.sg K (i + N)) (X K y N i)) _
    (fun c hc => by rw [ys_eq, xs_lt K y N c hc])]
  exact (fold K _ (fun r => K.mul (AltDiff.sg K r) (pwR K y (r * r))) N
    (fun r => by
      show K.mul (AltDiff.sg K (N + r + N)) (pwR K y (dist (N + r) N * dist (N + r) N)) = _
      rw [dist_right, show N + r + N = N + (N + r) by lib_nat, sg_mirror])
    (fun i j hij => by
      show K.mul (AltDiff.sg K (i + N)) (pwR K y (dist i N * dist i N)) = _
      rw [← hij, show i + j + 1 = i + (j + 1) by lib_nat, dist_left, sg_mirror])).trans
    (tS_fold K _ N).symm

/-- **Σ xs = U_N(y^{c²})** -/
theorem dot_xs (y : R) (N : Nat) :
    dot K 0 (xs K y N) (fun _ => K.one) = AltDiff.tU K (fun c => pwR K y (c * c)) N := by
  rw [dot_one, lenx, ThetaDup3.sumN_ext_lt K _ (X K y N) _ (fun c hc => xs_lt K y N c hc)]
  exact (fold K _ (fun r => pwR K y (r * r)) N
    (fun r => by
      show pwR K y (dist (N + r) N * dist (N + r) N) = _
      rw [dist_right])
    (fun i j hij => by
      show pwR K y (dist i N * dist i N) = _
      rw [← hij, show i + j + 1 = i + (j + 1) by lib_nat, dist_left])).trans
    (tU_fold K _ N).symm

end ThetaDup4

#print axioms ThetaDup4.sumN_split
#print axioms ThetaDup4.sumN_rev
#print axioms ThetaDup4.dist_right
#print axioms ThetaDup4.dist_left
#print axioms ThetaDup4.fold
#print axioms ThetaDup4.tS_fold
#print axioms ThetaDup4.tU_fold
#print axioms ThetaDup4.sg_mirror
#print axioms ThetaDup4.sum_E
#print axioms ThetaDup4.dot_ys
#print axioms ThetaDup4.dot_xs
