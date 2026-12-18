/-
  lib/PolyBern2T.lean — T46 shared library: rectangle trees of Bernstein certificates, and mixed certificates
  "sum of squares + tensor Bernstein part" for polynomials in two variables (lists in x of lists in y, lib/PolyShift2).
    RectTree, rtchk, rtchk_sound   rectangle trees (split in x or in y) with Bernstein leaves
    negLL1, subLL, ev2_subLL, mulLL, ev2_mapmul, ev2_mulLL   differences and products in two variables
    sosL, sosL_nn, mixchk, mix_sound   p = Σ c_k q_k^2 + Σ b_ij · basis (checked), c, b ≥ 0  ⇒  p ≥ 0 on the rectangle
    rtle_sound, mixle_sound        comparisons p ≤ q
    ex_diag        (x − y)^2 ≥ 0 on [0, 1]^2 (zero along the diagonal: no tensor Bernstein certificate exists)
    ex_amgm        x y ≤ (x^2 + y^2)/2 on [0, 1]^2
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PolyBern2
import lib.ChiPell

namespace LibPolyBern2T
open DetChain YMChain LibORingBnd LibRing LibPolyShift LibPolyShift2 LibPolyArith LibPolyBern LibPolyBernLH LibPolyBern2

section
variable {R : Type} (K : DetChain.CRing R)

def negLL1 (P : List (List R)) : List (List R) := smulLL K (K.neg K.one) P
def subLL (P Q : List (List R)) : List (List R) := addLL K P (negLL1 K Q)

theorem ev2_subLL (x y : R) (P Q : List (List R)) : ev2 K (subLL K P Q) x y = K.add (ev2 K P x y) (K.neg (ev2 K Q x y)) := by
  show ev2 K (addLL K P (smulLL K (K.neg K.one) Q)) x y = _
  rw [ev2_addLL, ev2_smulLL]; lib_ring

theorem ev2_mapmul (x y : R) (a : List R) : ∀ Q, ev2 K (Q.map (mulL K a)) x y = K.mul (ev K a y) (ev2 K Q x y)
  | [] => by show K.zero = K.mul (ev K a y) K.zero; lib_ring
  | c :: cs => by
    show K.add (ev K (mulL K a c) y) (K.mul x (ev2 K (cs.map (mulL K a)) x y)) = K.mul (ev K a y) (K.add (ev K c y) (K.mul x (ev2 K cs x y)))
    rw [ev_mulL, ev2_mapmul x y a cs]; lib_ring

def mulLL : List (List R) → List (List R) → List (List R)
  | [], _ => []
  | a :: P, Q => addLL K (Q.map (mulL K a)) ([] :: mulLL P Q)

/-- **Products in two variables.** -/
theorem ev2_mulLL (x y : R) (Q : List (List R)) : ∀ P, ev2 K (mulLL K P Q) x y = K.mul (ev2 K P x y) (ev2 K Q x y)
  | [] => by show K.zero = K.mul K.zero (ev2 K Q x y); lib_ring
  | a :: P => by
    show ev2 K (addLL K (Q.map (mulL K a)) ([] :: mulLL K P Q)) x y = K.mul (K.add (ev K a y) (K.mul x (ev2 K P x y))) (ev2 K Q x y)
    rw [ev2_addLL, ev2_mapmul]
    show K.add _ (K.add K.zero (K.mul x (ev2 K (mulLL K P Q) x y))) = _
    rw [ev2_mulLL x y Q P]; lib_ring

/-- Σ_k c_k q_k^2. -/
def sosL : List (Prod R (List (List R))) → List (List R)
  | [] => []
  | (c, q) :: rest => addLL K (smulLL K c (mulLL K q q)) (sosL rest)
end

section
variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def AllNNc : List (Prod R (List (List R))) → Prop
  | [] => True
  | (c, _) :: rest => And (O.le K.zero c) (AllNNc rest)

theorem sosL_nn (x y : R) : ∀ L, AllNNc K O L → O.le K.zero (ev2 K (sosL K L) x y)
  | [], _ => O.le_refl _
  | (c, q) :: rest, ⟨hc, hr⟩ => by
    show O.le K.zero (ev2 K (addLL K (smulLL K c (mulLL K q q)) (sosL K rest)) x y)
    rw [ev2_addLL, ev2_smulLL, ev2_mulLL]
    exact le_congr K O (by lib_ring) rfl (O.add_le_add _ _ _ _
      (O.mul_nonneg _ _ hc (LibChiPell.sq_nn K O (ev2 K q x y))) (sosL_nn x y rest hr))
end

open LibRat LibRatORing LibLDLCheck LibPolyCells

/-- rectangle trees: split in x or in y; leaves carry Bernstein coefficients. -/
inductive RectTree where
  | leaf : List (List Q) → RectTree
  | splitX : Q → RectTree → RectTree → RectTree
  | splitY : Q → RectTree → RectTree → RectTree

def rtchk (p : List (List Q)) (n m : Nat) : RectTree → Q → Q → Q → Q → Bool
  | RectTree.leaf b, l1, h1, l2, h2 => bchk2B p b n m l1 h1 l2 h2
  | RectTree.splitX c A B, l1, h1, l2, h2 => rtchk p n m A l1 c l2 h2 && rtchk p n m B c h1 l2 h2
  | RectTree.splitY c A B, l1, h1, l2, h2 => rtchk p n m A l1 h1 l2 c && rtchk p n m B l1 h1 c h2

/-- **Rectangle tree certificate.** -/
theorem rtchk_sound (p : List (List Q)) (n m : Nat) : ∀ t l1 h1 l2 h2, rtchk p n m t l1 h1 l2 h2 = true →
    ∀ x y, ratO.le l1 x → ratO.le x h1 → ratO.le l2 y → ratO.le y h2 → ratO.le ratR.zero (ev2 ratR p x y)
  | RectTree.leaf b, l1, h1, l2, h2, hc, x, y, a0, a1, b0, b1 => bern2_sound p b n m l1 h1 l2 h2 hc x y a0 a1 b0 b1
  | RectTree.splitX c A B, l1, h1, l2, h2, hc, x, y, a0, a1, b0, b1 =>
    match ratO.le_total x c with
    | Or.inl hx => rtchk_sound p n m A l1 c l2 h2 (andl _ _ hc) x y a0 hx b0 b1
    | Or.inr hx => rtchk_sound p n m B c h1 l2 h2 (andr _ _ hc) x y hx a1 b0 b1
  | RectTree.splitY c A B, l1, h1, l2, h2, hc, x, y, a0, a1, b0, b1 =>
    match ratO.le_total y c with
    | Or.inl hy => rtchk_sound p n m A l1 h1 l2 c (andl _ _ hc) x y a0 a1 b0 hy
    | Or.inr hy => rtchk_sound p n m B l1 h1 c h2 (andr _ _ hc) x y a0 a1 hy b1

theorem rtle_sound (p q : List (List Q)) (n m : Nat) (t : RectTree) (l1 h1 l2 h2 : Q)
    (hc : rtchk (subLL ratR q p) n m t l1 h1 l2 h2 = true) :
    ∀ x y, ratO.le l1 x → ratO.le x h1 → ratO.le l2 y → ratO.le y h2 → ratO.le (ev2 ratR p x y) (ev2 ratR q x y) :=
  fun x y a0 a1 b0 b1 => le_of_sub_nn ratR ratO (by
    have := rtchk_sound _ n m t l1 h1 l2 h2 hc x y a0 a1 b0 b1
    rw [ev2_subLL] at this; exact this)

def allnnc : List (Prod Q (List (List Q))) → Bool
  | [] => true
  | (c, _) :: rest => nnQ c && allnnc rest

theorem allnnc_sound : ∀ L, allnnc L = true → AllNNc ratR ratO L
  | [], _ => trivial
  | (c, _) :: rest, h => ⟨nnQ_sound c (andl _ _ h), allnnc_sound rest (andr _ _ h)⟩

/-- the mixed certificate: SOS part S and Bernstein part b with p = S + B. -/
def mixchk (p : List (List Q)) (S : List (Prod Q (List (List Q)))) (b : List (List Q)) (n m : Nat) (l1 h1 l2 h2 : Q) : Bool :=
  allnnc S && LibPolyShift2.allnn2 b && eqLL (addLL ratR (sosL ratR S) (sum2 ratR l1 h1 l2 h2 n m b 0)) p

/-- **Sum of squares + Bernstein.** -/
theorem mix_sound (p : List (List Q)) (S : List (Prod Q (List (List Q)))) (b : List (List Q)) (n m : Nat) (l1 h1 l2 h2 : Q)
    (hc : mixchk p S b n m l1 h1 l2 h2 = true) :
    ∀ x y, ratO.le l1 x → ratO.le x h1 → ratO.le l2 y → ratO.le y h2 → ratO.le ratR.zero (ev2 ratR p x y) :=
  fun x y a0 a1 b0 b1 => by
    rw [← eqLL_ev2 x y _ _ (andr _ _ hc), ev2_addLL]
    exact le_congr ratR ratO (by lib_ring) rfl (ratO.add_le_add _ _ _ _
      (sosL_nn ratR ratO x y S (allnnc_sound S (andl _ _ (andl _ _ hc))))
      (sum2_nn ratR ratO LibQBnd.q01 a0 a1 b0 b1 n m b 0 (LibPolyShift2.allnn2_sound b (andr _ _ (andl _ _ hc)))))

theorem mixle_sound (p q : List (List Q)) (S : List (Prod Q (List (List Q)))) (b : List (List Q)) (n m : Nat) (l1 h1 l2 h2 : Q)
    (hc : mixchk (subLL ratR q p) S b n m l1 h1 l2 h2 = true) :
    ∀ x y, ratO.le l1 x → ratO.le x h1 → ratO.le l2 y → ratO.le y h2 → ratO.le (ev2 ratR p x y) (ev2 ratR q x y) :=
  fun x y a0 a1 b0 b1 => le_of_sub_nn ratR ratO (by
    have := mix_sound _ S b n m l1 h1 l2 h2 hc x y a0 a1 b0 b1
    rw [ev2_subLL] at this; exact this)

/-- x − y as a list in x of lists in y. -/
def xmy : List (List Q) := [[ratR.zero, mkQ (-1) 0], [ratR.one]]

/-- **Example: (x − y)^2 ≥ 0 on [0, 1]^2.** -/
theorem ex_diag : ∀ x y, ratO.le ratR.zero x → ratO.le x ratR.one → ratO.le ratR.zero y → ratO.le y ratR.one →
    ratO.le ratR.zero (ev2 ratR [[ratR.zero, ratR.zero, ratR.one], [ratR.zero, mkQ (-2) 0], [ratR.one]] x y) :=
  mix_sound _ [(ratR.one, xmy)] [] 0 0 _ _ _ _ rfl

/-- **Example: x y ≤ (x^2 + y^2)/2 on [0, 1]^2.** -/
theorem ex_amgm : ∀ x y, ratO.le ratR.zero x → ratO.le x ratR.one → ratO.le ratR.zero y → ratO.le y ratR.one →
    ratO.le (ev2 ratR [[], [ratR.zero, ratR.one]] x y) (ev2 ratR [[ratR.zero, ratR.zero, mkQ 1 1], [], [mkQ 1 1]] x y) :=
  mixle_sound _ _ [(mkQ 1 1, xmy)] [] 0 0 _ _ _ _ rfl

end LibPolyBern2T

#print axioms LibPolyBern2T.ev2_subLL
#print axioms LibPolyBern2T.ev2_mapmul
#print axioms LibPolyBern2T.ev2_mulLL
#print axioms LibPolyBern2T.sosL_nn
#print axioms LibPolyBern2T.rtchk_sound
#print axioms LibPolyBern2T.rtle_sound
#print axioms LibPolyBern2T.allnnc_sound
#print axioms LibPolyBern2T.mix_sound
#print axioms LibPolyBern2T.mixle_sound
#print axioms LibPolyBern2T.ex_diag
#print axioms LibPolyBern2T.ex_amgm
