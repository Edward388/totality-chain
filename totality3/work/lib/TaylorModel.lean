/-
  lib/TaylorModel.lean — T46 shared library, cycle 91: Taylor-model enclosures ((2) of agent3 open/CERT_MIDDLE_RANGE.md).

  Over an ordered ring (K, P) with totality htot (x ≥ 0 ∨ −x ≥ 0) and an absolute-value function A (as data; computable on ℤ, ℚ), without division:
    close_mul_tot        |x| ≤ A, |y| ≤ B, B ≥ 0 ⇒ |xy| ≤ AB          (case split on the sign of x)
    nb p w               Σ |p_i| w^i   (Horner)
    ev_bound             |s| ≤ w ⇒ |p(s)| ≤ nb p w
    pw_bound             |s| ≤ w ⇒ |s^n| ≤ w^n
    tk n p               p = lo + X^n · hi  (truncation),  ev_tk
    Rep f p r w          |f(s) − p(s)| ≤ r for |s| ≤ w     (Taylor model)
    rep_poly, rep_add, rep_mul, rep_trunc, rep_mono
      product: f g ≈ (p q, r·nb q + r r' + nb p · r'),  truncation: (lo, r + w^n · nb hi w)
  Coefficients are elements of any ordered ring (integer coefficients via LibCastZ.castZ). agent3's plan: "evaluation bound Σ|p_i|w^i, product with truncation
  remainder, sums".

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CauchyMul
import lib.Poly

namespace LibTM
open DetChain LibRing LibCS LibGron LibCauchy LibPoly

variable {R : Type} (K : CRing R) (P : Pos K) (htot : ∀ x, P.nn x ∨ P.nn (K.neg x))

/-- Absolute-value function (data). -/
structure Abs where
  ab : R → R
  nn_ab : ∀ x, P.nn (ab x)
  close_ab : ∀ x, Close K P (ab x) x K.zero

theorem unfold_close {e x : R} (h : Close K P e x K.zero) :
    P.nn (K.add e (K.neg x)) ∧ P.nn (K.add e x) := by
  constructor
  · have := h.1; unfold le at this; rw [show sub K e (sub K x K.zero) = K.add e (K.neg x) by lib_ring] at this; exact this
  · have := h.2; unfold le at this; rw [show sub K e (sub K K.zero x) = K.add e x by lib_ring] at this; exact this

theorem fold_close {e x : R} (h1 : P.nn (K.add e (K.neg x))) (h2 : P.nn (K.add e x)) : Close K P e x K.zero := by
  constructor
  · unfold le; rw [show sub K e (sub K x K.zero) = K.add e (K.neg x) by lib_ring]; exact h1
  · unfold le; rw [show sub K e (sub K K.zero x) = K.add e x by lib_ring]; exact h2

include htot in
/-- **|xy| ≤ AB** (B ≥ 0; no division). -/
theorem close_mul_tot {A B x y : R} (hx : Close K P A x K.zero) (hy : Close K P B y K.zero) (hB : P.nn B) :
    Close K P (K.mul A B) (K.mul x y) K.zero := by
  have ⟨a1, a2⟩ := unfold_close K P hx
  have ⟨b1, b2⟩ := unfold_close K P hy
  cases htot x with
  | inl hx0 =>
    apply fold_close K P
    · rw [show K.add (K.mul A B) (K.neg (K.mul x y)) = K.add (K.mul (K.add A (K.neg x)) B) (K.mul x (K.add B (K.neg y))) by lib_ring]
      exact P.nn_add _ _ (P.nn_mul _ _ a1 hB) (P.nn_mul _ _ hx0 b1)
    · rw [show K.add (K.mul A B) (K.mul x y) = K.add (K.mul (K.add A (K.neg x)) B) (K.mul x (K.add B y)) by lib_ring]
      exact P.nn_add _ _ (P.nn_mul _ _ a1 hB) (P.nn_mul _ _ hx0 b2)
  | inr hx0 =>
    apply fold_close K P
    · rw [show K.add (K.mul A B) (K.neg (K.mul x y)) = K.add (K.mul (K.add A x) B) (K.mul (K.neg x) (K.add B y)) by lib_ring]
      exact P.nn_add _ _ (P.nn_mul _ _ a2 hB) (P.nn_mul _ _ hx0 b2)
    · rw [show K.add (K.mul A B) (K.mul x y) = K.add (K.mul (K.add A x) B) (K.mul (K.neg x) (K.add B (K.neg y))) by lib_ring]
      exact P.nn_add _ _ (P.nn_mul _ _ a2 hB) (P.nn_mul _ _ hx0 b1)

variable (Ab : Abs K P)

/-- Σ |p_i| w^i. -/
def nb (p : List R) (w : R) : R := ev K (p.map Ab.ab) w

theorem nb_nn {w : R} (hw : P.nn w) : ∀ p, P.nn (nb K P Ab p w)
  | [] => P.nn_zero
  | c :: p => by
    show P.nn (K.add (Ab.ab c) (K.mul w (nb K P Ab p w)))
    exact P.nn_add _ _ (Ab.nn_ab c) (P.nn_mul _ _ hw (nb_nn hw p))

include htot in
/-- **Evaluation bound.** |s| ≤ w ⇒ |p(s)| ≤ Σ |p_i| w^i. -/
theorem ev_bound {w s : R} (hw : P.nn w) (hs : Close K P w s K.zero) :
    ∀ p, Close K P (nb K P Ab p w) (ev K p s) K.zero
  | [] => close_refl K P P.nn_zero K.zero
  | c :: p => by
    show Close K P (K.add (Ab.ab c) (K.mul w (nb K P Ab p w))) (K.add c (K.mul s (ev K p s))) K.zero
    have h := close_add K P (Ab.close_ab c) (close_mul_tot K P htot hs (ev_bound hw hs p) (nb_nn K P Ab hw p))
    rw [show K.add K.zero K.zero = K.zero by lib_ring] at h
    exact h

include htot in
theorem pw_bound {w s : R} (hw : P.nn w) (hs : Close K P w s K.zero) : ∀ n,
    Close K P (LibRing.pw K w n) (LibRing.pw K s n) K.zero
  | 0 => by
    apply fold_close K P
    · rw [show K.add (LibRing.pw K w 0) (K.neg (LibRing.pw K s 0)) = K.zero by show K.add K.one (K.neg K.one) = _; lib_ring]
      exact P.nn_zero
    · rw [show K.add (LibRing.pw K w 0) (LibRing.pw K s 0) = K.add K.one K.one from rfl]
      exact P.nn_add _ _ (LibOF.nn_one K P) (LibOF.nn_one K P)
  | n + 1 => by
    show Close K P (K.mul (LibRing.pw K w n) w) (K.mul (LibRing.pw K s n) s) K.zero
    exact close_mul_tot K P htot (pw_bound hw hs n) hs hw

theorem pw_nn {w : R} (hw : P.nn w) : ∀ n, P.nn (LibRing.pw K w n)
  | 0 => LibOF.nn_one K P
  | n + 1 => P.nn_mul _ _ (pw_nn hw n) hw

/-! ## Truncation -/

def tk : Nat → List R → List R × List R
  | 0, p => ([], p)
  | _ + 1, [] => ([], [])
  | n + 1, c :: p => (c :: (tk n p).1, (tk n p).2)

theorem ev_tk (s : R) : ∀ n p, ev K p s = K.add (ev K (tk n p).1 s) (K.mul (LibRing.pw K s n) (ev K (tk n p).2 s))
  | 0, p => by show ev K p s = K.add K.zero (K.mul K.one (ev K p s)); lib_ring
  | n + 1, [] => by show K.zero = K.add K.zero (K.mul (LibRing.pw K s (n + 1)) K.zero); lib_ring
  | n + 1, c :: p => by
    show K.add c (K.mul s (ev K p s))
      = K.add (K.add c (K.mul s (ev K (tk n p).1 s))) (K.mul (K.mul (LibRing.pw K s n) s) (ev K (tk n p).2 s))
    rw [ev_tk s n p]; lib_ring

/-! ## Taylor models -/

/-- |f(s) − p(s)| ≤ r for |s| ≤ w. -/
def Rep (f : R → R) (p : List R) (r w : R) : Prop := ∀ s, Close K P w s K.zero → Close K P r (f s) (ev K p s)

theorem rep_poly (p : List R) (w : R) : Rep K P (fun s => ev K p s) p K.zero w :=
  fun s _ => close_refl K P P.nn_zero _

theorem rep_add {f g : R → R} {p q : List R} {r r' w : R} (hf : Rep K P f p r w) (hg : Rep K P g q r' w) :
    Rep K P (fun s => K.add (f s) (g s)) (addP K p q) (K.add r r') w := by
  intro s hs
  rw [ev_addP]
  exact close_add K P (hf s hs) (hg s hs)

theorem rep_mono {f : R → R} {p : List R} {r r' w : R} (hf : Rep K P f p r w) (h : le K P r r') : Rep K P f p r' w :=
  fun s hs => close_mono K P h (hf s hs)

include htot in
/-- **Product.** f g ≈ (p q, r·nb q + r r' + nb p · r'). -/
theorem rep_mul {f g : R → R} {p q : List R} {r r' w : R} (hw : P.nn w) (hr' : P.nn r')
    (hf : Rep K P f p r w) (hg : Rep K P g q r' w) :
    Rep K P (fun s => K.mul (f s) (g s)) (mulP K p q)
      (K.add (K.add (K.mul r (nb K P Ab q w)) (K.mul r r')) (K.mul (nb K P Ab p w) r')) w := by
  intro s hs
  rw [ev_mulP]
  -- fg − PQ = (f − P) Q + (f − P)(g − Q) + P (g − Q)
  have e1 := close_sub K P (hf s hs)
  have e2 := close_sub K P (hg s hs)
  have t1 := close_mul_tot K P htot e1 (ev_bound K P htot Ab hw hs q) (nb_nn K P Ab hw q)
  have t2 := close_mul_tot K P htot e1 e2 hr'
  have t3 := close_mul_tot K P htot (ev_bound K P htot Ab hw hs p) e2 hr'
  have := close_add K P (close_add K P t1 t2) t3
  apply close_of_sub K P
  rw [show K.add (K.add K.zero K.zero) K.zero = K.zero by lib_ring] at this
  rw [show sub K (K.mul (f s) (g s)) (K.mul (ev K p s) (ev K q s))
    = K.add (K.add (K.mul (sub K (f s) (ev K p s)) (ev K q s)) (K.mul (sub K (f s) (ev K p s)) (sub K (g s) (ev K q s))))
        (K.mul (ev K p s) (sub K (g s) (ev K q s))) by lib_ring]
  exact this

include htot in
/-- **Truncation.** (p, r) ⇒ (lo, r + w^n · nb hi w). -/
theorem rep_trunc {f : R → R} {p : List R} {r w : R} (hw : P.nn w) (n : Nat) (hf : Rep K P f p r w) :
    Rep K P f (tk n p).1 (K.add r (K.mul (LibRing.pw K w n) (nb K P Ab (tk n p).2 w))) w := by
  intro s hs
  have h1 := hf s hs
  have h2 := close_mul_tot K P htot (pw_bound K P htot hw hs n) (ev_bound K P htot Ab hw hs (tk n p).2) (nb_nn K P Ab hw _)
  have h3 := close_tri K P h1 (close_of_sub K P (by
    rw [show sub K (ev K p s) (ev K (tk n p).1 s) = K.mul (LibRing.pw K s n) (ev K (tk n p).2 s) by
      rw [ev_tk K s n p]; lib_ring]
    exact h2))
  exact h3

end LibTM

#print axioms LibTM.close_mul_tot
#print axioms LibTM.ev_bound
#print axioms LibTM.ev_tk
#print axioms LibTM.rep_add
#print axioms LibTM.rep_mul
#print axioms LibTM.rep_trunc
