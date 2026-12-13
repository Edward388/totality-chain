/-
  bsd/EvalZero.lean — BSD goal T39F-E1c-4 -3b (tool): evaluating an integer polynomial at a point some of whose
  coordinates are zero only sees the monomials that do not involve those coordinates. Used to read an addition-law
  tuple at P1 = O = [0 : 1 : 0] (X1 = Z1 = 0): only the monomials in Y1 alone remain.
    hit               does the exponent list put a positive power on a coordinate marked zero
    ZeroAt            the coordinates marked true in the pattern are zero
    dropZ             the polynomial with the hit monomials removed
    pow_zero_succ     0^(e+1) = 0
    mono_hit          a hit monomial evaluates to 0
    fold_drop         evalG p xs = evalG (dropZ zs p) xs when ZeroAt zs xs   (any start value)
    eval_drop         the statement
    mem_drop          the kept monomials do not hit a zero coordinate
  Lean 4 core plus stmt/bsdf/Sha, DetChain. Proofs by hand.
-/
import stmt.bsdf.Sha
import DetChain

namespace EvalZero
open Open.BSDF DetChain

/-- Does the exponent list put a positive power on a coordinate marked `true`? -/
def hit : List Bool → List Nat → Bool
  | [], _ => false
  | _ :: _, [] => false
  | b :: zs, e :: es =>
    match b with
    | false => hit zs es
    | true =>
      match e with
      | 0 => hit zs es
      | _ + 1 => true

/-- The coordinates marked `true` are zero (and the point has at least as many coordinates as the pattern). -/
def ZeroAt {R : Type} (K : CRing R) : List Bool → List R → Prop
  | [], _ => True
  | _ :: _, [] => False
  | b :: zs, x :: xs => (b = true → x = K.zero) ∧ ZeroAt K zs xs

/-- Keep `m` in front of `l` unless the flag is `true`. -/
def consIf {α : Type} : Bool → α → List α → List α
  | true, _, l => l
  | false, m, l => m :: l

/-- The polynomial with the monomials hitting a zero coordinate removed. -/
def dropZ (zs : List Bool) : IPoly → IPoly
  | [] => []
  | m :: p => consIf (hit zs m.2) m (dropZ zs p)

theorem pow_zero_succ {R : Type} (K : CRing R) (e : Nat) : powG K.mul K.one K.zero (e + 1) = K.zero :=
  mul_zero K (powG K.mul K.one K.zero e)

/-- **A hit monomial evaluates to zero.** -/
theorem mono_hit {R : Type} (K : CRing R) :
    ∀ (zs : List Bool) (es : List Nat) (xs : List R), hit zs es = true → ZeroAt K zs xs →
      monoG K.mul K.one es xs = K.zero
  | [], _, _, h, _ => Bool.noConfusion h
  | _ :: _, [], _, h, _ => Bool.noConfusion h
  | _ :: _, _ :: _, [], _, hz => False.elim hz
  | false :: zs, e :: es, x :: xs, h, hz => by
    show K.mul (powG K.mul K.one x e) (monoG K.mul K.one es xs) = K.zero
    rw [mono_hit K zs es xs h (And.right hz)]
    exact mul_zero K _
  | true :: zs, 0 :: es, x :: xs, h, hz => by
    show K.mul K.one (monoG K.mul K.one es xs) = K.zero
    rw [mono_hit K zs es xs h (And.right hz)]
    exact K.one_mul _
  | true :: _, (e + 1) :: es, x :: xs, _, hz => by
    show K.mul (powG K.mul K.one x (e + 1)) (monoG K.mul K.one es xs) = K.zero
    rw [(And.left hz) rfl, pow_zero_succ K e]
    exact zero_mul' K _

/-- **Removing the hit monomials does not change the fold.** -/
theorem fold_drop {R : Type} (K : CRing R) (ofInt : Int → R) (zs : List Bool) (xs : List R)
    (hz : ZeroAt K zs xs) : ∀ (p : IPoly) (s : R),
    p.foldl (fun s m => K.add s (K.mul (ofInt m.1) (monoG K.mul K.one m.2 xs))) s
      = (dropZ zs p).foldl (fun s m => K.add s (K.mul (ofInt m.1) (monoG K.mul K.one m.2 xs))) s
  | [], _ => rfl
  | m :: p, s => by
    show p.foldl _ (K.add s (K.mul (ofInt m.1) (monoG K.mul K.one m.2 xs)))
      = (consIf (hit zs m.2) m (dropZ zs p)).foldl _ s
    cases h : hit zs m.2 with
    | true =>
      rw [mono_hit K zs m.2 xs h hz, mul_zero K, add_zero' K]
      exact fold_drop K ofInt zs xs hz p s
    | false =>
      exact fold_drop K ofInt zs xs hz p _

/-- **Evaluation at a point with zero coordinates sees only the monomials avoiding them.** -/
theorem eval_drop {R : Type} (K : CRing R) (ofInt : Int → R) (zs : List Bool) (xs : List R)
    (hz : ZeroAt K zs xs) (p : IPoly) :
    evalG K.add K.mul K.zero K.one ofInt p xs = evalG K.add K.mul K.zero K.one ofInt (dropZ zs p) xs :=
  fold_drop K ofInt zs xs hz p K.zero

/-- **The monomials kept by dropZ do not hit a zero coordinate.** -/
theorem mem_drop (zs : List Bool) : ∀ (p : IPoly) (m : Int × List Nat), m ∈ dropZ zs p → hit zs m.2 = false
  | [], _, h => nomatch h
  | m' :: p, m, h => by
    cases hh : hit zs m'.2 with
    | true =>
      have h1 : m ∈ consIf (hit zs m'.2) m' (dropZ zs p) := h
      rw [hh] at h1
      exact mem_drop zs p m h1
    | false =>
      have h1 : m ∈ consIf (hit zs m'.2) m' (dropZ zs p) := h
      rw [hh] at h1
      cases h1 with
      | head => exact hh
      | tail _ h2 => exact mem_drop zs p m h2

end EvalZero

#print axioms EvalZero.hit
#print axioms EvalZero.ZeroAt
#print axioms EvalZero.consIf
#print axioms EvalZero.dropZ
#print axioms EvalZero.pow_zero_succ
#print axioms EvalZero.mono_hit
#print axioms EvalZero.fold_drop
#print axioms EvalZero.eval_drop
#print axioms EvalZero.mem_drop
