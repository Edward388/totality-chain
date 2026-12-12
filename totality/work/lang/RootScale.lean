/-
  lang/RootScale — roots under the Newton-polygon rescaling (TowerExists step T3). With LibPoly.ev (lib/Poly):
      ev (sc c p) x = ev p (c x),
  so if g(c y) = T h(y) coefficientwise and h = H1 H2 with H1(β) = 0, then g(c β) = 0: a root of a factor of the
  rescaled polynomial h (slope moved to 0, lang/ScaleY) gives a root of g. With c = ℓ^s these are the roots of g of
  valuation s.
    ev_scal, ev_sc       ev (c p) x = c ev p x;  ev (sc c p) x = ev p (c x)
    ev_nilE, ev_ext      coefficient-equal lists have the same values
    ev_addR, ev_mulR     values of sums and products (found/Mot58 lists)
    root_scale           g(c y) = T h(y), h(β) = 0 ⇒ g(c β) = 0
    root_scale_fac       the same with h = H1 H2 and H1(β) = 0
  Lean 4 core plus lib/Poly and lang/ScaleY; proofs by hand (lib_ring), no axioms.
-/
import lib.Poly
import lang.ScaleY

namespace RootScale

open DetChain LibRing
open LibPoly (ev ev_cons)
open Found.Mot57 (coef Ext)
open Found.Mot58 (addR scal mulR)
open ScaleY (sc)

section
variable {R : Type} (K : CRing R)

theorem ev_scal (c x : R) : ∀ p : List R, ev K (scal K c p) x = K.mul c (ev K p x)
  | [] => by
    show K.zero = K.mul c K.zero
    lib_ring
  | a :: p => by
    show K.add (K.mul c a) (K.mul x (ev K (scal K c p) x)) = K.mul c (K.add a (K.mul x (ev K p x)))
    rw [ev_scal c x p]
    lib_ring

/-- **evaluation of the rescaled polynomial**. -/
theorem ev_sc (c x : R) : ∀ p : List R, ev K (sc K c p) x = ev K p (K.mul c x)
  | [] => rfl
  | a :: p => by
    show K.add a (K.mul x (ev K (scal K c (sc K c p)) x)) = K.add a (K.mul (K.mul c x) (ev K p (K.mul c x)))
    rw [ev_scal, ev_sc c x p]
    lib_ring

/-- a list coefficient-equal to [] has value 0. -/
theorem ev_nilE (x : R) : ∀ q : List R, Ext K [] q → K.zero = ev K q x
  | [], _ => rfl
  | b :: q, h => by
    have h0 : K.zero = b := h 0
    have ih : K.zero = ev K q x := ev_nilE x q (fun i => h (i + 1))
    show K.zero = K.add b (K.mul x (ev K q x))
    rw [← ih, ← h0]
    lib_ring

theorem ev_ext (x : R) : ∀ p q : List R, Ext K p q → ev K p x = ev K q x
  | [], q, h => ev_nilE K x q h
  | a :: p, q, h => ev_consE x a p (ev_ext x p) q h
where
  ev_consE (x a : R) (p : List R) (ihp : ∀ q : List R, Ext K p q → ev K p x = ev K q x) :
      ∀ q : List R, Ext K (a :: p) q → ev K (a :: p) x = ev K q x
    | [], h => (ev_nilE K x (a :: p) (fun i => (h i).symm)).symm
    | b :: q, h => by
      have h0 : a = b := h 0
      have ih : ev K p x = ev K q x := ihp q (fun i => h (i + 1))
      show K.add a (K.mul x (ev K p x)) = K.add b (K.mul x (ev K q x))
      rw [h0, ih]

theorem ev_addR (x : R) : ∀ p q : List R, ev K (addR K p q) x = K.add (ev K p x) (ev K q x)
  | [], q => by
    show ev K q x = K.add K.zero (ev K q x)
    lib_ring
  | a :: p, [] => by
    show ev K (a :: p) x = K.add (ev K (a :: p) x) K.zero
    lib_ring
  | a :: p, b :: q => by
    show K.add (K.add a b) (K.mul x (ev K (addR K p q) x))
      = K.add (K.add a (K.mul x (ev K p x))) (K.add b (K.mul x (ev K q x)))
    rw [ev_addR x p q]
    lib_ring

theorem ev_mulR (x : R) : ∀ p q : List R, ev K (mulR K p q) x = K.mul (ev K p x) (ev K q x)
  | [], q => by
    show K.zero = K.mul K.zero (ev K q x)
    lib_ring
  | a :: p, q => by
    show ev K (addR K (scal K a q) (K.zero :: mulR K p q)) x = K.mul (K.add a (K.mul x (ev K p x))) (ev K q x)
    rw [ev_addR, ev_scal, ev_cons, ev_mulR x p q]
    lib_ring

/-- **roots under rescaling**: g(c y) = T h(y) and h(β) = 0 give g(c β) = 0. -/
theorem root_scale (c T β : R) (g h : List R) (hgh : Ext K (sc K c g) (scal K T h)) (hr : ev K h β = K.zero) :
    ev K g (K.mul c β) = K.zero := by
  rw [← ev_sc, ev_ext K β _ _ hgh, ev_scal, hr]
  lib_ring

/-- the same for a root of a factor H1 of h. -/
theorem root_scale_fac (c T β : R) (g h H1 H2 : List R) (hgh : Ext K (sc K c g) (scal K T h))
    (hf : Ext K h (mulR K H1 H2)) (hr : ev K H1 β = K.zero) : ev K g (K.mul c β) = K.zero := by
  apply root_scale K c T β g h hgh
  rw [ev_ext K β _ _ hf, ev_mulR, hr]
  lib_ring

end

end RootScale

#print axioms RootScale.ev_scal
#print axioms RootScale.ev_sc
#print axioms RootScale.ev_nilE
#print axioms RootScale.ev_ext
#print axioms RootScale.ev_addR
#print axioms RootScale.ev_mulR
#print axioms RootScale.root_scale
#print axioms RootScale.root_scale_fac
