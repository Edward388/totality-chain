/-
  lang/MonicDiv — division by a monic polynomial over any commutative ring (P2d-0.c2, degree control for HenselFac),
  as an identity of coefficient lists (valid in finite rings such as ℤ/ℓ^k, where pointwise identities are weaker).
  Lists are lowest degree first; coef, Ext (coefficient equality), addR, scal, mulR are those of found/Mot57–58.
  The monic divisor is G = g ++ [1] (degree r = g.length). The remainder always has exactly r coefficients.
    lastD d s        the last entry of s (d if s is empty)
    redL t s g       the first r coefficients of s − t·G
    red_ext          s.length = r + 1  ⇒  s = top(s)·G + redL top s g        (coefficientwise)
    divM g p         (quotient, remainder) of p by G, by recursion from the top coefficient
    divM_len         rem.length = r
    divM_ext         p = q·G + rem                                           (coefficientwise)
    ev_ext, ev_addR, ev_scal, ev_mulR   evaluation respects Ext, addR, scal, mulR
    divM_spec        the pointwise form p(x) = q(x)·G(x) + rem(x), a corollary of divM_ext
  Lean 4 core plus lib/Poly and found/Mot58; proofs by hand (lib_ring), no axioms.
-/
import lib.Poly
import found.Mot58

namespace MonicDiv

open DetChain LibRing LibPoly
open Found.Mot57 (coef Ext ext_symm)
open Found.Mot58 (addR scal mulR coef_add)

variable {R : Type} (K : CRing R)

/-- the last entry of a list (d for the empty list). -/
def lastD : R → List R → R
  | d, [] => d
  | _, a :: l => lastD a l

/-- the first g.length coefficients of s − t·(g ++ [1]). -/
def redL (t : R) : List R → List R → List R
  | s0 :: s, g0 :: g => sub K s0 (K.mul t g0) :: redL t s g
  | [], g0 :: g => K.neg (K.mul t g0) :: redL t [] g
  | _, [] => []

/-- n zero coefficients. -/
def zerosL : Nat → List R
  | 0 => []
  | n + 1 => K.zero :: zerosL n

theorem coef_zerosL : ∀ (n i : Nat), coef K (zerosL K n) i = K.zero
  | 0, _ => rfl
  | _ + 1, 0 => rfl
  | n + 1, i + 1 => coef_zerosL n i

theorem len_zerosL : ∀ n, (zerosL K n).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (len_zerosL n)

theorem len_redL (t : R) : ∀ (s g : List R), (redL K t s g).length = g.length
  | _ :: _, [] => rfl
  | [], [] => rfl
  | _ :: s, _ :: g => congrArg Nat.succ (len_redL t s g)
  | [], _ :: g => congrArg Nat.succ (len_redL t [] g)

/-- **one reduction**: a list of length r + 1 is top · G plus a list of length r, coefficientwise. -/
theorem red_ext : ∀ (g s : List R) (d : R), s.length = g.length + 1 →
    Ext K s (addR K (scal K (lastD d s) (g ++ [K.one])) (redL K (lastD d s) s g))
  | [], [], _, h => Nat.noConfusion h
  | [], [s0], _, _ => fun i => match i with
    | 0 => by
      show s0 = K.mul s0 K.one
      lib_ring
    | _ + 1 => rfl
  | [], _ :: _ :: _, _, h => Nat.noConfusion (Nat.succ.inj h)
  | _ :: _, [], _, h => Nat.noConfusion h
  | g0 :: g, s0 :: s, _, h => fun i => match i with
    | 0 => by
      show s0 = K.add (K.mul (lastD s0 s) g0) (sub K s0 (K.mul (lastD s0 s) g0))
      lib_ring
    | i + 1 => red_ext g s s0 (Nat.succ.inj h) i

/-- (quotient, remainder) of p by g ++ [1]. -/
def divM (g : List R) : List R → List R × List R
  | [] => ([], zerosL K g.length)
  | c :: p =>
    (lastD K.zero (c :: (divM g p).2) :: (divM g p).1,
     redL K (lastD K.zero (c :: (divM g p).2)) (c :: (divM g p).2) g)

/-- the remainder has exactly g.length coefficients. -/
theorem divM_len (g : List R) : ∀ p : List R, (divM K g p).2.length = g.length
  | [] => len_zerosL K g.length
  | c :: p => len_redL K _ (c :: (divM K g p).2) g

/-- **division by a monic polynomial**: p = q·G + rem as coefficient lists. -/
theorem divM_ext (g : List R) : ∀ p : List R,
    Ext K p (addR K (mulR K (divM K g p).1 (g ++ [K.one])) (divM K g p).2)
  | [] => fun i => (coef_zerosL K g.length i).symm
  | c :: p => fun i => by
    have hr := red_ext K g (c :: (divM K g p).2) K.zero (congrArg Nat.succ (divM_len K g p)) i
    have ih := divM_ext g p
    rw [coef_add] at hr
    show coef K (c :: p) i = coef K (addR K (addR K
      (scal K (lastD K.zero (c :: (divM K g p).2)) (g ++ [K.one]))
      (K.zero :: mulR K (divM K g p).1 (g ++ [K.one])))
      (redL K (lastD K.zero (c :: (divM K g p).2)) (c :: (divM K g p).2) g)) i
    rw [coef_add, coef_add]
    generalize coef K (scal K (lastD K.zero (c :: (divM K g p).2)) (g ++ [K.one])) i = A at hr ⊢
    generalize coef K (redL K (lastD K.zero (c :: (divM K g p).2)) (c :: (divM K g p).2) g) i = B at hr ⊢
    cases i with
    | zero =>
      have hr' : c = K.add A B := hr
      show c = K.add (K.add A K.zero) B
      rw [hr']; lib_ring
    | succ j =>
      have hr' : coef K (divM K g p).2 j = K.add A B := hr
      have ih' := ih j
      rw [coef_add, hr'] at ih'
      show coef K p j = K.add (K.add A (coef K (mulR K (divM K g p).1 (g ++ [K.one])) j)) B
      rw [ih']; lib_ring

/-- a list coefficient-equal to [] evaluates to 0. -/
theorem ev_nilExt (x : R) : ∀ p : List R, Ext K p [] → ev K p x = K.zero
  | [], _ => rfl
  | a :: p, h => by
    have h0 : a = K.zero := h 0
    show K.add a (K.mul x (ev K p x)) = K.zero
    rw [h0, ev_nilExt x p (fun i => h (i + 1))]; lib_ring

/-- evaluation respects coefficient equality. -/
theorem ev_ext (x : R) : ∀ p q : List R, Ext K p q → ev K p x = ev K q x
  | [], q, h => (ev_nilExt K x q (ext_symm K _ _ h)).symm
  | a :: p, [], h => ev_nilExt K x (a :: p) h
  | a :: p, b :: q, h => by
    have h0 : a = b := h 0
    show K.add a (K.mul x (ev K p x)) = K.add b (K.mul x (ev K q x))
    rw [h0, ev_ext x p q (fun i => h (i + 1))]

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
    rw [ev_addR x p q]; lib_ring

theorem ev_scal (c x : R) : ∀ p : List R, ev K (scal K c p) x = K.mul c (ev K p x)
  | [] => by
    show K.zero = K.mul c K.zero
    lib_ring
  | a :: p => by
    show K.add (K.mul c a) (K.mul x (ev K (scal K c p) x)) = K.mul c (K.add a (K.mul x (ev K p x)))
    rw [ev_scal c x p]; lib_ring

theorem ev_mulR (x : R) (q : List R) : ∀ p : List R, ev K (mulR K p q) x = K.mul (ev K p x) (ev K q x)
  | [] => by
    show K.zero = K.mul K.zero (ev K q x)
    lib_ring
  | a :: p => by
    show ev K (addR K (scal K a q) (K.zero :: mulR K p q)) x = K.mul (K.add a (K.mul x (ev K p x))) (ev K q x)
    rw [ev_addR, ev_scal]
    show K.add (K.mul a (ev K q x)) (K.add K.zero (K.mul x (ev K (mulR K p q) x))) = _
    rw [ev_mulR x q p]; lib_ring

/-- the pointwise form, a corollary of divM_ext: p(x) = q(x)·G(x) + rem(x). -/
theorem divM_spec (g : List R) (x : R) (p : List R) :
    ev K p x = K.add (K.mul (ev K (divM K g p).1 x) (ev K (g ++ [K.one]) x)) (ev K (divM K g p).2 x) := by
  rw [ev_ext K x _ _ (divM_ext K g p), ev_addR, ev_mulR]

end MonicDiv

#print axioms MonicDiv.lastD
#print axioms MonicDiv.redL
#print axioms MonicDiv.zerosL
#print axioms MonicDiv.coef_zerosL
#print axioms MonicDiv.len_zerosL
#print axioms MonicDiv.len_redL
#print axioms MonicDiv.red_ext
#print axioms MonicDiv.divM
#print axioms MonicDiv.divM_len
#print axioms MonicDiv.divM_ext
#print axioms MonicDiv.ev_nilExt
#print axioms MonicDiv.ev_ext
#print axioms MonicDiv.ev_addR
#print axioms MonicDiv.ev_scal
#print axioms MonicDiv.ev_mulR
#print axioms MonicDiv.divM_spec
