/-
  ym/GridCmp — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, part 10): sums over grids in three coordinates with an
  additive error.  The degree M of the bump of ym/BumpErr is fixed first and the step of the grid is made small afterwards, so the change of the
  bump over one block need only be small in the additive sense.
    pw_li    0 ≤ a, b ≤ 1 and a ≤ b + η give a^M ≤ b^M + M η
    bl_ad    ym/BlockSum.bl_le with an additive error:  p Σ a ≤ q Σ b + p q N η
    s3       the sum over the points (a, b, c) of a grid
    bl_3     **p³ Σ F ≤ q³ Σ G + (p q N)³ η when F ≤ G + η on blocks of q³ points of the first and p³ points of the second grid**
    s3_mo    a larger function has the larger sum
  The error is relative to the number (p q N)³, that is, to the volume; no bump is put in here.
  Over every ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.BlockSum
import ym.PolyCut

namespace GridCmp

open UVRec (to_sub of_cert nn_add)
open SU2Char (cN)
open BlockSum
open PolyCut (pw)

section
variable {R : Type} (K : DetChain.CRing R) (O : YMChain.ORing K)

theorem pw_01 (h1 : O.le K.zero K.one) (a : R) (a0 : O.le K.zero a) (a1 : O.le a K.one) : ∀ M, O.le K.zero (pw K a M) ∧ O.le (pw K a M) K.one
  | 0 => ⟨h1, O.le_refl _⟩
  | M + 1 => by
    obtain ⟨i, j⟩ := pw_01 h1 a a0 a1 M
    refine ⟨O.mul_nonneg _ _ a0 i, ?_⟩
    show O.le (K.mul a (pw K a M)) K.one
    generalize pw K a M = A at i j ⊢
    exact of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ a1) (O.mul_nonneg _ _ a0 (to_sub K O _ _ j))) (by lib_ring)

/-- **the change of a power** -/
theorem pw_li (h1 : O.le K.zero K.one) (a b η : R) (a0 : O.le K.zero a) (a1 : O.le a K.one) (b0 : O.le K.zero b) (b1 : O.le b K.one) (e0 : O.le K.zero η)
    (h : O.le a (K.add b η)) : ∀ M, O.le (pw K a M) (K.add (pw K b M) (K.mul (cN K M) η))
  | 0 => by
    show O.le K.one (K.add K.one (K.mul K.zero η))
    have e : K.add K.one (K.mul K.zero η) = K.one := by lib_ring
    rw [e]
    exact O.le_refl _
  | M + 1 => by
    have i := to_sub K O _ _ (pw_li h1 a b η a0 a1 b0 b1 e0 h M)
    obtain ⟨p, q⟩ := pw_01 K O h1 a a0 a1 M
    have n0 := O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 M) e0
    show O.le (K.mul a (pw K a M)) (K.add (K.mul b (pw K b M)) (K.mul (K.add K.one (cN K M)) η))
    generalize pw K a M = A at i p q ⊢
    generalize pw K b M = B at i ⊢
    generalize cN K M = m at i n0 ⊢
    have g1 := O.mul_nonneg _ _ (to_sub K O _ _ h) p
    have g2 := O.mul_nonneg _ _ b0 i
    have g3 := O.mul_nonneg _ _ (to_sub K O _ _ b1) n0
    have g4 := O.mul_nonneg _ _ e0 (to_sub K O _ _ q)
    exact of_cert K O _ _ _ (nn_add K O _ _ (nn_add K O _ _ g1 g2) (nn_add K O _ _ g3 g4)) (by lib_ring)

/-! ## sums -/

theorem sN_mo (f g : Nat → R) : ∀ n, (∀ i, i < n → O.le (f i) (g i)) → O.le (sN K f n) (sN K g n)
  | 0, _ => O.le_refl _
  | n + 1, h => O.add_le_add _ _ _ _ (sN_mo f g n (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h n (Nat.lt_succ_self n))

theorem sN_c (c : R) (f : Nat → R) : ∀ n, sN K (fun i => K.mul c (f i)) n = K.mul c (sN K f n)
  | 0 => by
    show K.zero = K.mul c K.zero
    lib_ring
  | n + 1 => by
    show K.add (sN K (fun i => K.mul c (f i)) n) (K.mul c (f n)) = K.mul c (K.add (sN K f n) (f n))
    rw [sN_c c f n]
    generalize sN K f n = s
    lib_ring

theorem sN_ac (f : Nat → R) (η : R) : ∀ n, sN K (fun i => K.add (f i) η) n = K.add (sN K f n) (K.mul (cN K n) η)
  | 0 => by
    show K.zero = K.add K.zero (K.mul K.zero η)
    lib_ring
  | n + 1 => by
    show K.add (sN K (fun i => K.add (f i) η) n) (K.add (f n) η) = K.add (K.add (sN K f n) (f n)) (K.mul (K.add K.one (cN K n)) η)
    rw [sN_ac f η n]
    generalize sN K f n = s
    generalize cN K n = m
    lib_ring

/-- **two grids with an additive error** -/
theorem bl_ad (a b : Nat → R) (η : R) (p q N : Nat) (h : ∀ j, j < N → ∀ i, i < q → ∀ i', i' < p → O.le (a (q * j + i)) (K.add (b (p * j + i')) η)) :
    O.le (K.mul (cN K p) (sN K a (q * N))) (K.add (K.mul (cN K q) (sN K b (p * N))) (K.mul (K.mul (cN K p) (K.mul (cN K q) (cN K N))) η)) := by
  have t := bl_le K O a (fun m => K.add (b m) η) K.one p q N (fun j hj i hi i' hi' => by
    rw [K.one_mul]
    exact h j hj i hi i' hi')
  rw [sN_ac, SU2CharExp.cN_mul] at t
  refine of_cert K O _ _ _ (to_sub K O _ _ t) ?_
  generalize sN K a (q * N) = A
  generalize sN K b (p * N) = B
  generalize cN K N = n
  generalize cN K p = P
  generalize cN K q = Q
  lib_ring

/-- the sum over a grid in three coordinates -/
def s3 (F : Nat → Nat → Nat → R) (n : Nat) : R := sN K (fun a => sN K (fun b => sN K (fun c => F a b c) n) n) n

theorem s3_mo (F G : Nat → Nat → Nat → R) (n : Nat) (h : ∀ a b c, a < n → b < n → c < n → O.le (F a b c) (G a b c)) : O.le (s3 K F n) (s3 K G n) :=
  sN_mo K O _ _ n (fun a ha => sN_mo K O _ _ n (fun b hb => sN_mo K O _ _ n (fun c hc => h a b c ha hb hc)))

/-- **two grids in three coordinates** -/
theorem bl_3 (F G : Nat → Nat → Nat → R) (η : R) (p q N : Nat)
    (h : ∀ j1, j1 < N → ∀ i1, i1 < q → ∀ k1, k1 < p → ∀ j2, j2 < N → ∀ i2, i2 < q → ∀ k2, k2 < p → ∀ j3, j3 < N → ∀ i3, i3 < q → ∀ k3, k3 < p →
      O.le (F (q * j1 + i1) (q * j2 + i2) (q * j3 + i3)) (K.add (G (p * j1 + k1) (p * j2 + k2) (p * j3 + k3)) η)) :
    O.le (K.mul (cN K p) (K.mul (cN K p) (K.mul (cN K p) (s3 K F (q * N)))))
      (K.add (K.mul (cN K q) (K.mul (cN K q) (K.mul (cN K q) (s3 K G (p * N)))))
        (K.mul (K.mul (cN K p) (K.mul (cN K q) (cN K N))) (K.mul (K.mul (cN K p) (K.mul (cN K q) (cN K N))) (K.mul (K.mul (cN K p) (K.mul (cN K q) (cN K N))) η)))) := by
  have t := bl_ad K O (fun a => K.mul (cN K p) (sN K (fun b => K.mul (cN K p) (sN K (fun c => F a b c) (q * N))) (q * N)))
    (fun a => K.mul (cN K q) (sN K (fun b => K.mul (cN K q) (sN K (fun c => G a b c) (p * N))) (p * N)))
    (K.mul (K.mul (cN K p) (K.mul (cN K q) (cN K N))) (K.mul (K.mul (cN K p) (K.mul (cN K q) (cN K N))) η)) p q N
    (fun j1 a1 i1 a2 k1 a3 => bl_ad K O (fun b => K.mul (cN K p) (sN K (fun c => F (q * j1 + i1) b c) (q * N)))
      (fun b => K.mul (cN K q) (sN K (fun c => G (p * j1 + k1) b c) (p * N))) (K.mul (K.mul (cN K p) (K.mul (cN K q) (cN K N))) η) p q N
      (fun j2 b1 i2 b2 k2 b3 => bl_ad K O (fun c => F (q * j1 + i1) (q * j2 + i2) c) (fun c => G (p * j1 + k1) (p * j2 + k2) c) η p q N
        (fun j3 c1 i3 c2 k3 c3 => h j1 a1 i1 a2 k1 a3 j2 b1 i2 b2 k2 b3 j3 c1 i3 c2 k3 c3)))
  have e : ∀ (c : R) (H : Nat → Nat → Nat → R) (n : Nat), sN K (fun a => K.mul c (sN K (fun b => K.mul c (sN K (fun c => H a b c) n)) n)) n = K.mul c (K.mul c (s3 K H n)) := fun c H n => by
    rw [sN_c K c (fun a => sN K (fun b => K.mul c (sN K (fun c => H a b c) n)) n) n]
    refine congrArg (K.mul c) ?_
    refine Eq.trans ?_ (sN_c K c (fun a => sN K (fun b => sN K (fun c => H a b c) n) n) n)
    exact sN_eq _ _ (fun a => sN_c K c (fun b => sN K (fun c => H a b c) n) n) n
  rw [e, e] at t
  exact t
where
  sN_eq (f g : Nat → R) (h : ∀ i, f i = g i) : ∀ n, sN K f n = sN K g n
    | 0 => rfl
    | n + 1 => by
      show K.add (sN K f n) (f n) = K.add (sN K g n) (g n)
      rw [sN_eq f g h n, h n]
end

end GridCmp
#print axioms GridCmp.pw_01
#print axioms GridCmp.pw_li
#print axioms GridCmp.sN_mo
#print axioms GridCmp.sN_c
#print axioms GridCmp.sN_ac
#print axioms GridCmp.bl_ad
#print axioms GridCmp.s3_mo
#print axioms GridCmp.bl_3
