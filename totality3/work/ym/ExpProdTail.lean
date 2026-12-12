/-
  ym/ExpProdTail — T45C-g1 step 36 (Wilson weight, part 4): the size of the bound of ym/ExpProdE.
  For x_p ≥ 0, c_k ≥ 0, c_0 = 1 and the exponential law:
    rect_le_tri     (Σ_{i≤N1} a_i)(Σ_{j≤K} b_j) ≤ Tri(a, b, N1 + K)          (nonnegative a, b)
    prodR_le        Π_{p<P} E_N(x_p) ≤ E_{P·N}(Σ_{p<P} x_p)
    tail_split      E_{N+d}(x) = E_N(x) + Σ_{j<d} c_{N+1+j} x^{N+1+j}
    geo_sum         2 t_{M+j+1} ≤ t_{M+j} for all j ⇒ Σ_{j<d} t_{M+j} ≤ 2 t_M
    geo_pow         2 t_{M+j+1} ≤ t_{M+j} for all j ⇒ 2^j t_{M+j} ≤ t_M
    prod_sum_tail   Π_{p≤P} E_N(x_p) − E_N(Σ_{p≤P} x_p) ≤ 2 c_{N+1} X^{N+1}, X = Σ x_p, when the terms of E(X) halve from N + 1
  With c_k = 1/k! the terms halve once N + 2 ≥ 2X, and then c_{N+1}X^{N+1} → 0 geometrically: the bound of
  ExpProdE.I_prod_sum tends to 0 as the truncation N grows.
  Lean 4 core only, no axioms.
-/
import ym.ExpProdE

namespace ExpProdTail

open YMChain LinkIntegral ExpProdE

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem nn_add {a b : R} (ha : O.le K.zero a) (hb : O.le K.zero b) : O.le K.zero (K.add a b) := by
  have s := O.add_le_add _ _ _ _ ha hb
  rw [show K.add K.zero K.zero = K.zero from by lib_ring] at s
  exact s

theorem le_add_r (a : R) {b : R} (hb : O.le K.zero b) : O.le a (K.add a b) := by
  have s := O.add_le_add _ _ _ _ (O.le_refl a) hb
  rw [show K.add a K.zero = a from by lib_ring] at s
  exact s

theorem sumR_nn (f : Nat → R) (hf : ∀ k, O.le K.zero (f k)) : ∀ n, O.le K.zero (sumR K f n)
  | 0 => O.le_refl _
  | n + 1 => nn_add K O (sumR_nn f hf n) (hf n)

theorem sumR_le_app (f : Nat → R) (hf : ∀ k, O.le K.zero (f k)) (n d : Nat) : O.le (sumR K f n) (sumR K f (n + d)) := by
  rw [sumR_append K f n d]
  exact le_add_r K O _ (sumR_nn K O _ (fun j => hf (j + n)) d)

theorem pw_nn (x : R) (hx : O.le K.zero x) (h1 : O.le K.zero K.one) : ∀ k, O.le K.zero (pwR K x k)
  | 0 => h1
  | k + 1 => O.mul_nonneg _ _ (pw_nn x hx h1 k) hx

theorem tri_nn (b : Nat → R) (hb : ∀ k, O.le K.zero (b k)) : ∀ N (a : Nat → R), (∀ k, O.le K.zero (a k)) →
    O.le K.zero (tri K a b N)
  | 0, a, ha => O.mul_nonneg _ _ (ha 0) (hb 0)
  | N + 1, a, ha => nn_add K O (O.mul_nonneg _ _ (ha 0) (sumR_nn K O b hb (N + 2)))
      (tri_nn b hb N (fun i => a (i + 1)) (fun i => ha (i + 1)))

theorem mul_le_l (c : R) {x y : R} (hc : O.le K.zero c) (h : O.le x y) : O.le (K.mul c x) (K.mul c y) := by
  have s := O.mul_le_mul_right _ _ c h hc
  rw [K.mul_comm x c, K.mul_comm y c] at s
  exact s

/-- **rectangle ≤ triangle** for nonnegative sequences -/
theorem rect_le_tri (b : Nat → R) (hb : ∀ k, O.le K.zero (b k)) : ∀ N1 (a : Nat → R), (∀ k, O.le K.zero (a k)) →
    ∀ Kk, O.le (K.mul (sumR K a (N1 + 1)) (sumR K b (Kk + 1))) (tri K a b (N1 + Kk))
  | 0, a, ha, Kk => by
    rw [Nat.zero_add Kk]
    cases Kk with
    | zero =>
      show O.le (K.mul (K.add K.zero (a 0)) (K.add K.zero (b 0))) (K.mul (a 0) (b 0))
      rw [show K.mul (K.add K.zero (a 0)) (K.add K.zero (b 0)) = K.mul (a 0) (b 0) from by
        generalize a 0 = u; generalize b 0 = w; lib_ring]
      exact O.le_refl _
    | succ k =>
      show O.le (K.mul (K.add K.zero (a 0)) (sumR K b (k + 2)))
        (K.add (K.mul (a 0) (sumR K b (k + 2))) (tri K (fun i => a (i + 1)) b k))
      rw [show K.mul (K.add K.zero (a 0)) (sumR K b (k + 2)) = K.mul (a 0) (sumR K b (k + 2)) from by
        generalize a 0 = u; generalize sumR K b (k + 2) = w; lib_ring]
      exact le_add_r K O _ (tri_nn K O b hb k _ (fun i => ha (i + 1)))
  | N1 + 1, a, ha, Kk => by
    rw [Nat.add_right_comm N1 1 Kk]
    show O.le (K.mul (sumR K a (N1 + 1 + 1)) (sumR K b (Kk + 1)))
      (K.add (K.mul (a 0) (sumR K b (N1 + Kk + 2))) (tri K (fun i => a (i + 1)) b (N1 + Kk)))
    rw [sumR_split K a (N1 + 1)]
    have ih := rect_le_tri b hb N1 (fun i => a (i + 1)) (fun i => ha (i + 1)) Kk
    have hB : O.le (sumR K b (Kk + 1)) (sumR K b (N1 + Kk + 2)) := by
      have s := sumR_le_app K O b hb (Kk + 1) (N1 + 1)
      rw [Nat.add_comm (Kk + 1) (N1 + 1), Nat.add_right_comm N1 1 (Kk + 1)] at s
      exact s
    have hm := mul_le_l K O (a 0) (ha 0) hB
    have t := O.add_le_add _ _ _ _ hm ih
    rw [show K.mul (K.add (a 0) (sumR K (fun k => a (k + 1)) (N1 + 1))) (sumR K b (Kk + 1))
      = K.add (K.mul (a 0) (sumR K b (Kk + 1))) (K.mul (sumR K (fun i => a (i + 1)) (N1 + 1)) (sumR K b (Kk + 1))) from by
        generalize a 0 = u; generalize sumR K (fun k => a (k + 1)) (N1 + 1) = s
        generalize sumR K b (Kk + 1) = w; lib_ring]
    exact t

/-- P·N by recursion on P -/
def mulN (N : Nat) : Nat → Nat
  | 0 => 0
  | P + 1 => mulN N P + N

variable (cf : Nat → R)

theorem expR_nn (h1 : O.le K.zero K.one) (hc : ∀ k, O.le K.zero (cf k)) (N : Nat) (x : R) (hx : O.le K.zero x) :
    O.le K.zero (expR K cf N x) :=
  sumR_nn K O _ (fun k => O.mul_nonneg _ _ (hc k) (pw_nn K O x hx h1 k)) (N + 1)

/-- **Π_{p<P} E_N(x_p) ≤ E_{P·N}(Σ x_p)** -/
theorem prodR_le (h1 : O.le K.zero K.one) (hc : ∀ k, O.le K.zero (cf k)) (h0 : cf 0 = K.one)
    (hlaw : ∀ (u w : R) n, K.mul (cf n) (pwR K (K.add u w) n)
      = conv K (fun i => K.mul (cf i) (pwR K u i)) (fun j => K.mul (cf j) (pwR K w j)) n)
    (x : Nat → R) (hx : ∀ p, O.le K.zero (x p)) (N : Nat) :
    ∀ P, O.le (prodR K cf N x P) (expR K cf (mulN N P) (sumR K x P))
  | 0 => by
    show O.le K.one (K.add K.zero (K.mul (cf 0) K.one))
    rw [h0, show K.add K.zero (K.mul K.one K.one) = K.one from by lib_ring]
    exact O.le_refl _
  | P + 1 => by
    have ih := prodR_le h1 hc h0 hlaw x hx N P
    have hS : O.le K.zero (sumR K x P) := sumR_nn K O x hx P
    have hE := expR_nn K O cf h1 hc N (x P) (hx P)
    have s1 := O.mul_le_mul_right _ _ _ ih hE
    have s2 := rect_le_tri K O (fun j => K.mul (cf j) (pwR K (x P) j))
      (fun j => O.mul_nonneg _ _ (hc j) (pw_nn K O _ (hx P) h1 j)) (mulN N P)
      (fun i => K.mul (cf i) (pwR K (sumR K x P) i)) (fun i => O.mul_nonneg _ _ (hc i) (pw_nn K O _ hS h1 i)) N
    rw [← tri_eq K] at s2
    have e : sumR K (conv K (fun i => K.mul (cf i) (pwR K (sumR K x P) i)) (fun j => K.mul (cf j) (pwR K (x P) j)))
        (mulN N P + N + 1) = expR K cf (mulN N (P + 1)) (sumR K x (P + 1)) :=
      sumR_ext K _ _ (fun n => (hlaw (sumR K x P) (x P) n).symm) _
    rw [e] at s2
    exact O.le_trans _ _ _ s1 s2

/-- E_{N+d}(x) = E_N(x) + Σ_{j<d} c_{N+1+j} x^{N+1+j} -/
theorem tail_split (x : R) (N d : Nat) :
    expR K cf (N + d) x = K.add (expR K cf N x) (sumR K (fun j => K.mul (cf (j + (N + 1))) (pwR K x (j + (N + 1)))) d) := by
  unfold expR
  rw [Nat.add_right_comm N d 1]
  exact sumR_append K _ (N + 1) d

/-- geometric tail -/
theorem geo_sum (t : Nat → R) (M : Nat) (ht : ∀ j, O.le K.zero (t (M + j)))
    (hr : ∀ j, O.le (K.add (t (M + j + 1)) (t (M + j + 1))) (t (M + j))) :
    ∀ d, O.le (K.add (sumR K (fun j => t (M + j)) d) (K.add (t (M + d)) (t (M + d)))) (K.add (t M) (t M))
  | 0 => by
    show O.le (K.add K.zero (K.add (t (M + 0)) (t (M + 0)))) (K.add (t M) (t M))
    rw [show K.add K.zero (K.add (t (M + 0)) (t (M + 0))) = K.add (t M) (t M) from by
      show K.add K.zero (K.add (t M) (t M)) = _
      generalize t M = u; lib_ring]
    exact O.le_refl _
  | d + 1 => by
    have ih := geo_sum t M ht hr d
    have s := O.add_le_add _ _ _ _ (O.le_refl (K.add (sumR K (fun j => t (M + j)) d) (t (M + d)))) (hr d)
    have e1 : K.add (K.add (sumR K (fun j => t (M + j)) d) (t (M + d))) (K.add (t (M + d + 1)) (t (M + d + 1)))
        = K.add (sumR K (fun j => t (M + j)) (d + 1)) (K.add (t (M + (d + 1))) (t (M + (d + 1)))) := rfl
    have e2 : K.add (K.add (sumR K (fun j => t (M + j)) d) (t (M + d))) (t (M + d))
        = K.add (sumR K (fun j => t (M + j)) d) (K.add (t (M + d)) (t (M + d))) := by
      generalize sumR K (fun j => t (M + j)) d = s; generalize t (M + d) = u; lib_ring
    rw [e1, e2] at s
    exact O.le_trans _ _ _ s ih

theorem geo_sum_le (t : Nat → R) (M : Nat) (ht : ∀ j, O.le K.zero (t (M + j)))
    (hr : ∀ j, O.le (K.add (t (M + j + 1)) (t (M + j + 1))) (t (M + j))) (d : Nat) :
    O.le (sumR K (fun j => t (M + j)) d) (K.add (t M) (t M)) :=
  O.le_trans _ _ _ (le_add_r K O _ (nn_add K O (ht d) (ht d))) (geo_sum K O t M ht hr d)

/-- **the size of the ExpProdE bound**: if the terms t_k = c_k X^k of E(X), X = Σ_{p≤P} x_p, halve from N + 1 on,
    Π_{p≤P} E_N(x_p) − E_N(X) ≤ 2 t_{N+1} -/
theorem prod_sum_tail (h1 : O.le K.zero K.one) (hc : ∀ k, O.le K.zero (cf k)) (h0 : cf 0 = K.one)
    (hlaw : ∀ (u w : R) n, K.mul (cf n) (pwR K (K.add u w) n)
      = conv K (fun i => K.mul (cf i) (pwR K u i)) (fun j => K.mul (cf j) (pwR K w j)) n)
    (x : Nat → R) (hx : ∀ p, O.le K.zero (x p)) (N P : Nat)
    (hr : ∀ j, O.le (K.add (K.mul (cf (N + 1 + j + 1)) (pwR K (sumR K x (P + 1)) (N + 1 + j + 1)))
        (K.mul (cf (N + 1 + j + 1)) (pwR K (sumR K x (P + 1)) (N + 1 + j + 1))))
      (K.mul (cf (N + 1 + j)) (pwR K (sumR K x (P + 1)) (N + 1 + j)))) :
    O.le (K.add (prodR K cf N x (P + 1)) (K.neg (expR K cf N (sumR K x (P + 1)))))
      (K.add (K.mul (cf (N + 1)) (pwR K (sumR K x (P + 1)) (N + 1)))
        (K.mul (cf (N + 1)) (pwR K (sumR K x (P + 1)) (N + 1)))) := by
  have hp := prodR_le K O cf h1 hc h0 hlaw x hx N (P + 1)
  have e : mulN N (P + 1) = N + mulN N P := Nat.add_comm _ _
  rw [e, tail_split K cf] at hp
  have hX : O.le K.zero (sumR K x (P + 1)) := sumR_nn K O x hx (P + 1)
  have g := geo_sum_le K O (fun k => K.mul (cf k) (pwR K (sumR K x (P + 1)) k)) (N + 1)
    (fun j => O.mul_nonneg _ _ (hc _) (pw_nn K O _ hX h1 _)) hr (mulN N P)
  have g' : O.le (sumR K (fun j => K.mul (cf (j + (N + 1))) (pwR K (sumR K x (P + 1)) (j + (N + 1)))) (mulN N P))
      (K.add (K.mul (cf (N + 1)) (pwR K (sumR K x (P + 1)) (N + 1)))
        (K.mul (cf (N + 1)) (pwR K (sumR K x (P + 1)) (N + 1)))) := by
    rw [sumR_ext K _ (fun j => K.mul (cf (N + 1 + j)) (pwR K (sumR K x (P + 1)) (N + 1 + j)))
      (fun j => by rw [Nat.add_comm j (N + 1)]) (mulN N P)]
    exact g
  have s := O.add_le_add _ _ _ _ hp (O.le_refl (K.neg (expR K cf N (sumR K x (P + 1)))))
  have e2 : K.add (K.add (expR K cf N (sumR K x (P + 1)))
      (sumR K (fun j => K.mul (cf (j + (N + 1))) (pwR K (sumR K x (P + 1)) (j + (N + 1)))) (mulN N P)))
      (K.neg (expR K cf N (sumR K x (P + 1))))
      = sumR K (fun j => K.mul (cf (j + (N + 1))) (pwR K (sumR K x (P + 1)) (j + (N + 1)))) (mulN N P) := by
    generalize expR K cf N (sumR K x (P + 1)) = A
    generalize sumR K (fun j => K.mul (cf (j + (N + 1))) (pwR K (sumR K x (P + 1)) (j + (N + 1)))) (mulN N P) = B
    lib_ring
  rw [e2] at s
  exact O.le_trans _ _ _ s g'

end ExpProdTail

#print axioms ExpProdTail.rect_le_tri
#print axioms ExpProdTail.prodR_le
#print axioms ExpProdTail.tail_split
#print axioms ExpProdTail.geo_sum_le
#print axioms ExpProdTail.prod_sum_tail
