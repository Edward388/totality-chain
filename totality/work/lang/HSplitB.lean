/-
  lang/HSplitB — splitting off linear factors at approximate roots, one root at a time (LGL P2d-0, T4, K7c,
  MG9d-2: the layer polynomial splits, toward AlgClos.Tower.galois). In polRing over a commutative ring, write
  P_L = Π_(s ∈ L) (x − s) and say that H splits along L up to m with multiplier c when
      c · H = P_L · Q + m · E                                                                     (Split)
  for some polynomials Q, E. The empty list gives Split with c = 1 (split_nil). If t is an approximate root,
  H(t) = m e, and P_L(t) is invertible up to D, B · P_L(t) = D + m F, then H splits along t :: L with multiplier
  c D (split_step): D Q(t) is divisible by m, so D Q = (x − t) Q′ + m e′ (lang/HSplitA.approx_factor).
    evP, lin, cst, lprod, Split, nextQ, evP_add, evP_mul, evP_mk, evP_cst, cst_mul, split_nil, ring_id, step_wit, split_step
  Lean 4 core plus lang/HSplitA and lang/RootScale; proofs by hand (lib_ring), no axioms.
-/
import lang.HSplitA
import lang.RootScale
import lib.RingTac

namespace HSplitB

open DetChain LibRing
open LibPoly (ev divLin)
open Found.Mot57 (Ext)
open Found.Mot58 (mulR addR)
open Found.Mot60 (ZTest PolT mk polRing mk_eq mk_val ext_mk)
open HenselDeg (mk_add mk_mul)

section
variable {R : Type} (K : CRing R) (Z : ZTest K)

/-- evaluation of a trimmed polynomial. -/
def evP (X : PolT K Z) (t : R) : R := ev K X.1 t

/-- the linear polynomial x − s. -/
def lin (s : R) : PolT K Z := mk K Z [K.neg s, K.one]

/-- the constant polynomial a. -/
def cst (a : R) : PolT K Z := mk K Z [a]

/-- the product of the linear factors x − s, s ∈ L. -/
def lprod : List R → PolT K Z
  | [] => (polRing K Z).one
  | s :: L => (polRing K Z).mul (lin K Z s) (lprod L)

/-- H splits along L up to m with multiplier c: c H = P_L Q + m E. -/
def Split (m c : R) (H : List R) (L : List R) : Prop :=
  Exists fun Q : PolT K Z => Exists fun E : PolT K Z =>
    (polRing K Z).mul (cst K Z c) (mk K Z H)
      = (polRing K Z).add ((polRing K Z).mul (lprod K Z L) Q) ((polRing K Z).mul (cst K Z m) E)

theorem evP_mk (l : List R) (t : R) : evP K Z (mk K Z l) t = ev K l t :=
  RootScale.ev_ext K t _ _ (ext_mk K Z l)

theorem evP_add (X Y : PolT K Z) (t : R) :
    evP K Z ((polRing K Z).add X Y) t = K.add (evP K Z X t) (evP K Z Y t) := by
  show ev K (mk K Z (addR K X.1 Y.1)).1 t = _
  rw [RootScale.ev_ext K t _ _ (ext_mk K Z _), RootScale.ev_addR]
  rfl

theorem evP_mul (X Y : PolT K Z) (t : R) :
    evP K Z ((polRing K Z).mul X Y) t = K.mul (evP K Z X t) (evP K Z Y t) := by
  show ev K (mk K Z (mulR K X.1 Y.1)).1 t = _
  rw [RootScale.ev_ext K t _ _ (ext_mk K Z _), RootScale.ev_mulR]
  rfl

theorem evP_cst (a t : R) : evP K Z (cst K Z a) t = a := by
  rw [cst, evP_mk]
  show K.add a (K.mul t K.zero) = a
  lib_ring

theorem cst_mul (a b : R) : cst K Z (K.mul a b) = (polRing K Z).mul (cst K Z a) (cst K Z b) := by
  rw [cst, cst, cst, ← mk_mul K Z]
  exact mk_eq K Z _ _ (fun i => by
    cases i with
    | zero =>
      show K.mul a b = K.add (K.mul a b) K.zero
      lib_ring
    | succ _ => rfl)

/-- **the empty list**: H = 1 · H + m · 0. -/
theorem split_nil (m : R) (H : List R) : Split K Z m K.one H [] := by
  refine ⟨mk K Z H, (polRing K Z).zero, ?_⟩
  show (polRing K Z).mul (polRing K Z).one (mk K Z H)
    = (polRing K Z).add ((polRing K Z).mul (polRing K Z).one (mk K Z H)) ((polRing K Z).mul (cst K Z m) (polRing K Z).zero)
  lib_ring

/-- the ring identity of the last step, in any commutative ring. -/
theorem ring_id {S : Type} (P : CRing S) (Pl Lt q W Dc mc E : S) :
    P.add (P.mul Pl (P.add (P.mul Lt q) (P.mul mc W))) (P.mul Dc (P.mul mc E))
      = P.add (P.mul (P.mul Lt Pl) q) (P.mul mc (P.add (P.mul Pl W) (P.mul Dc E))) := by
  lib_ring

/-- the next quotient: D Q divided by x − t. -/
def nextQ (D t : R) (Q : PolT K Z) : PolT K Z := mk K Z (divLin K t ((polRing K Z).mul (cst K Z D) Q).1).1

/-- **one more approximate root, with the quotient named**: from c H = P_L Q + m E, H(t) = m e and
    B P_L(t) = D + m F, the multiplier c D splits H along t :: L with quotient nextQ D t Q. -/
theorem step_wit (m c D B F e t : R) (H L : List R) (Q E : PolT K Z)
    (hQ : (polRing K Z).mul (cst K Z c) (mk K Z H)
      = (polRing K Z).add ((polRing K Z).mul (lprod K Z L) Q) ((polRing K Z).mul (cst K Z m) E))
    (hH : ev K H t = K.mul m e) (hB : K.mul B (evP K Z (lprod K Z L) t) = K.add D (K.mul m F)) :
    Exists fun E' : PolT K Z => (polRing K Z).mul (cst K Z (K.mul c D)) (mk K Z H)
      = (polRing K Z).add ((polRing K Z).mul (lprod K Z (t :: L)) (nextQ K Z D t Q)) ((polRing K Z).mul (cst K Z m) E') := by
  have hev : evP K Z ((polRing K Z).mul (cst K Z c) (mk K Z H)) t
      = evP K Z ((polRing K Z).add ((polRing K Z).mul (lprod K Z L) Q) ((polRing K Z).mul (cst K Z m) E)) t :=
    congrArg (fun X => evP K Z X t) hQ
  rw [evP_add, evP_mul, evP_mul, evP_mul, evP_cst, evP_cst, evP_mk, hH] at hev
  have h1 : K.mul D (evP K Z Q t)
      = K.add (K.mul (K.mul B (evP K Z (lprod K Z L) t)) (evP K Z Q t)) (K.neg (K.mul (K.mul m F) (evP K Z Q t))) := by
    rw [hB]
    lib_ring
  have h2 : K.mul (K.mul B (evP K Z (lprod K Z L) t)) (evP K Z Q t)
      = K.mul B (K.mul (evP K Z (lprod K Z L) t) (evP K Z Q t)) := by lib_ring
  have h3 : K.mul (evP K Z (lprod K Z L) t) (evP K Z Q t)
      = K.add (K.mul c (K.mul m e)) (K.neg (K.mul m (evP K Z E t))) := by
    rw [hev]
    lib_ring
  have hq : ev K ((polRing K Z).mul (cst K Z D) Q).1 t
      = K.mul m (K.add (K.add (K.mul B (K.mul c e)) (K.neg (K.mul B (evP K Z E t)))) (K.neg (K.mul F (evP K Z Q t)))) := by
    show evP K Z ((polRing K Z).mul (cst K Z D) Q) t = _
    rw [evP_mul, evP_cst, h1, h2, h3]
    lib_ring
  have hf := HSplitA.approx_factor K Z t m _ _ hq
  rw [mk_val K Z] at hf
  refine ⟨(polRing K Z).add ((polRing K Z).mul (lprod K Z L)
      (mk K Z [K.add (K.add (K.mul B (K.mul c e)) (K.neg (K.mul B (evP K Z E t)))) (K.neg (K.mul F (evP K Z Q t)))]))
      ((polRing K Z).mul (cst K Z D) E), ?_⟩
  rw [cst_mul K Z c D]
  have e1 : (polRing K Z).mul ((polRing K Z).mul (cst K Z c) (cst K Z D)) (mk K Z H)
      = (polRing K Z).mul (cst K Z D) ((polRing K Z).mul (cst K Z c) (mk K Z H)) := by lib_ring
  rw [e1, hQ]
  have e2 : (polRing K Z).mul (cst K Z D)
        ((polRing K Z).add ((polRing K Z).mul (lprod K Z L) Q) ((polRing K Z).mul (cst K Z m) E))
      = (polRing K Z).add ((polRing K Z).mul (lprod K Z L) ((polRing K Z).mul (cst K Z D) Q))
          ((polRing K Z).mul (cst K Z D) ((polRing K Z).mul (cst K Z m) E)) := by lib_ring
  rw [e2, hf]
  exact ring_id (polRing K Z) (lprod K Z L) (lin K Z t) (nextQ K Z D t Q) _ (cst K Z D) (cst K Z m) E

/-- **one more approximate root**: H(t) = m e and B P_L(t) = D + m F give a splitting along t :: L. -/
theorem split_step (m c D B F e t : R) (H L : List R) (hs : Split K Z m c H L) (hH : ev K H t = K.mul m e)
    (hB : K.mul B (evP K Z (lprod K Z L) t) = K.add D (K.mul m F)) : Split K Z m (K.mul c D) H (t :: L) := by
  obtain ⟨Q, E, hQ⟩ := hs
  obtain ⟨E', h⟩ := step_wit K Z m c D B F e t H L Q E hQ hH hB
  exact ⟨nextQ K Z D t Q, E', h⟩

end

end HSplitB

#print axioms HSplitB.evP_mk
#print axioms HSplitB.evP_add
#print axioms HSplitB.evP_mul
#print axioms HSplitB.evP_cst
#print axioms HSplitB.cst_mul
#print axioms HSplitB.split_nil
#print axioms HSplitB.ring_id
#print axioms HSplitB.step_wit
#print axioms HSplitB.split_step
