/-
  lang/CompHom — composition with a fixed polynomial is a ring map, and the shifts x ↦ x + a, x ↦ x − a are
  inverse (LGL P2d-0, T4, Tr19b). Over a commutative ring with a zero test, for C_q(p) = mk (p ∘ q)
  (lib/PolyComp.compP, in the ring polRing of trimmed lists):
      C_q(p + p') = C_q(p) + C_q(p'),   C_q(c p) = [c] C_q(p),   C_q(p p') = C_q(p) C_q(p'),     (comp_add, comp_mul)
      C_q(r) = x  ⇒  C_q(p ∘ r) = p,                                                          (comp_inv)
      C_[b,1]([c,1]) = x  when c + b = 0.                                                        (shift_x)
  All identities are coefficient identities (equalities in polRing), not pointwise ones.
    comp_cons, comp_nil, single_add, zero_single, comp_add, comp_scal, comp_zero_cons, comp_mul, mk_cons,
    comp_single, comp_inv, shift_x, shift_inv
  Lean 4 core plus lang/SplitLast and lib/PolyComp; proofs by hand (lib_ring), no axioms.
-/
import lang.SplitLast
import lib.PolyComp

namespace CompHom

open DetChain
open LibPoly (addP mulP)
open LibPolyComp (compP)
open Found.Mot57 (Ext ext_trans)
open Found.Mot58 (addR scal mulR cons_congr)
open Found.Mot59 (shift_mul one_mul)
open Found.Mot60 (ZTest PolT mk polRing mk_eq mk_val)
open HenselDeg (mk_add mk_mul mk_cmul)

variable {R : Type} (K : CRing R) (Z : ZTest K)

theorem comp_cons (q : List R) (c : R) (p : List R) :
    mk K Z (compP K q (c :: p)) = (polRing K Z).add (mk K Z [c]) ((polRing K Z).mul (mk K Z q) (mk K Z (compP K q p))) := by
  show mk K Z (addP K [c] (mulP K q (compP K q p))) = _
  rw [SplitLast.addP_eq, SplitLast.mulP_eq, mk_add, mk_mul]

theorem comp_nil (q : List R) : mk K Z (compP K q []) = (polRing K Z).zero := mk_val K Z (polRing K Z).zero

theorem single_add (a b : R) : mk K Z [K.add a b] = (polRing K Z).add (mk K Z [a]) (mk K Z [b]) := mk_add K Z [a] [b]

theorem zero_single : mk K Z [K.zero] = (polRing K Z).zero :=
  (mk_eq K Z [K.zero] [] (fun i => match i with
    | 0 => rfl
    | _ + 1 => rfl)).trans (mk_val K Z (polRing K Z).zero)

/-- **C_q(p + p') = C_q(p) + C_q(p').** -/
theorem comp_add (q : List R) : ∀ p p' : List R,
    mk K Z (compP K q (addR K p p')) = (polRing K Z).add (mk K Z (compP K q p)) (mk K Z (compP K q p'))
  | [], p' => by
    show mk K Z (compP K q p') = (polRing K Z).add (mk K Z (compP K q [])) (mk K Z (compP K q p'))
    rw [comp_nil]
    lib_ring
  | a :: p, [] => by
    show mk K Z (compP K q (a :: p)) = (polRing K Z).add (mk K Z (compP K q (a :: p))) (mk K Z (compP K q []))
    rw [comp_nil]
    lib_ring
  | a :: p, b :: p' => by
    show mk K Z (compP K q (K.add a b :: addR K p p')) = _
    rw [comp_cons, comp_cons, comp_cons, comp_add q p p', single_add]
    lib_ring

/-- **C_q(c p) = [c] C_q(p).** -/
theorem comp_scal (q : List R) (c : R) : ∀ p : List R,
    mk K Z (compP K q (scal K c p)) = (polRing K Z).mul (mk K Z [c]) (mk K Z (compP K q p))
  | [] => by
    show mk K Z (compP K q []) = (polRing K Z).mul (mk K Z [c]) (mk K Z (compP K q []))
    rw [comp_nil]
    lib_ring
  | a :: p => by
    show mk K Z (compP K q (K.mul c a :: scal K c p)) = _
    rw [comp_cons, comp_cons, comp_scal q c p, mk_cmul]
    lib_ring

theorem comp_zero_cons (q X : List R) :
    mk K Z (compP K q (K.zero :: X)) = (polRing K Z).mul (mk K Z q) (mk K Z (compP K q X)) := by
  rw [comp_cons, zero_single]
  lib_ring

/-- **C_q(p p') = C_q(p) C_q(p').** -/
theorem comp_mul (q p' : List R) : ∀ p : List R,
    mk K Z (compP K q (mulR K p p')) = (polRing K Z).mul (mk K Z (compP K q p)) (mk K Z (compP K q p'))
  | [] => by
    show mk K Z (compP K q []) = (polRing K Z).mul (mk K Z (compP K q [])) (mk K Z (compP K q p'))
    rw [comp_nil]
    lib_ring
  | a :: p => by
    show mk K Z (compP K q (addR K (scal K a p') (K.zero :: mulR K p p'))) = _
    rw [comp_add, comp_scal, comp_zero_cons, comp_mul q p' p, comp_cons]
    lib_ring

/-- c :: p = [c] + x p. -/
theorem mk_cons (c : R) (p : List R) :
    mk K Z (c :: p) = (polRing K Z).add (mk K Z [c]) ((polRing K Z).mul (mk K Z [K.zero, K.one]) (mk K Z p)) := by
  rw [← mk_mul, ← mk_add]
  apply mk_eq
  have e1 : Ext K (mulR K [K.zero, K.one] p) (K.zero :: p) :=
    ext_trans K _ _ _ (shift_mul K [K.one] p) (cons_congr K _ _ _ _ rfl (one_mul K p))
  have e2 : Ext K (addR K [c] (mulR K [K.zero, K.one] p)) (addR K [c] (K.zero :: p)) :=
    Found.Mot58.add_congr K _ _ _ _ (fun _ => rfl) e1
  refine fun i => ((e2 i).trans ?_).symm
  show Found.Mot57.coef K (K.add c K.zero :: addR K [] p) i = Found.Mot57.coef K (c :: p) i
  have ec : K.add c K.zero = c := by lib_ring
  rw [ec]
  rfl

theorem comp_single (q : List R) (c : R) : mk K Z (compP K q [c]) = mk K Z [c] := by
  rw [comp_cons, comp_nil]
  lib_ring

/-- **C_q(r) = x ⇒ C_q(p ∘ r) = p.** -/
theorem comp_inv (q r : List R) (hr : mk K Z (compP K q r) = mk K Z [K.zero, K.one]) :
    ∀ p : List R, mk K Z (compP K q (compP K r p)) = mk K Z p
  | [] => by
    show mk K Z (compP K q []) = mk K Z []
    rw [comp_nil]
    exact (comp_nil K Z q).symm
  | c :: p => by
    show mk K Z (compP K q (addP K [c] (mulP K r (compP K r p)))) = _
    rw [SplitLast.addP_eq, SplitLast.mulP_eq, comp_add, comp_mul, comp_single, hr, comp_inv q r hr p]
    exact (mk_cons K Z c p).symm

/-- **C_[b,1]([c,1]) = x when c + b = 0.** -/
theorem shift_x (b c : R) (hbc : K.add c b = K.zero) :
    mk K Z (compP K [b, K.one] [c, K.one]) = mk K Z [K.zero, K.one] := by
  rw [comp_cons, comp_single, mk_cons K Z b [K.one]]
  have e : (polRing K Z).add (mk K Z [c]) (mk K Z [b]) = (polRing K Z).zero := by
    rw [← single_add, hbc, zero_single]
  have e1 : mk K Z [K.one] = (polRing K Z).one := rfl
  rw [e1]
  have e2 : (polRing K Z).add (mk K Z [c]) ((polRing K Z).mul
      ((polRing K Z).add (mk K Z [b]) ((polRing K Z).mul (mk K Z [K.zero, K.one]) (polRing K Z).one))
      (polRing K Z).one)
      = (polRing K Z).add ((polRing K Z).add (mk K Z [c]) (mk K Z [b])) (mk K Z [K.zero, K.one]) := by
    lib_ring
  rw [e2, e]
  lib_ring

/-- **the shifts x + a and x − a are inverse**: C_[a,1](p ∘ [−a, 1]) = p. -/
theorem shift_inv (a : R) (p : List R) :
    mk K Z (compP K [a, K.one] (compP K [K.neg a, K.one] p)) = mk K Z p :=
  comp_inv K Z [a, K.one] [K.neg a, K.one] (shift_x K Z a (K.neg a) (by lib_ring)) p

end CompHom

#print axioms CompHom.comp_cons
#print axioms CompHom.comp_nil
#print axioms CompHom.single_add
#print axioms CompHom.zero_single
#print axioms CompHom.comp_add
#print axioms CompHom.comp_scal
#print axioms CompHom.comp_zero_cons
#print axioms CompHom.comp_mul
#print axioms CompHom.mk_cons
#print axioms CompHom.comp_single
#print axioms CompHom.comp_inv
#print axioms CompHom.shift_x
#print axioms CompHom.shift_inv
