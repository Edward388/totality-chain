/-
  lib/PolyBernLH.lean — T46 shared library: Bernstein certificates on arbitrary intervals [l, h] without division,
  in the basis (x − l)^k (h − x)^(n−k), and bisection trees whose leaves carry Bernstein coefficients.
    basLH, basLH_nn    (x − l)^k (h − x)^(n−k) is nonnegative on [l, h]
    sumLH, sumLH_nn    nonnegative combinations
    bchkLH, bernLH_sound   b ≥ 0 and Σ_k b_k (x − l)^k (h − x)^(n−k) = p (checked over Q)  ⇒  p ≥ 0 on [l, h]
    BernTree, btchk, btchk_sound   bisection tree with Bernstein leaves
    btle_sound         comparison p ≤ q on [l, h]
    ex_dbl             (2x − 1)^2 ≥ 0 on [0, 1] (split at the double root 1/2; checked by rfl)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PolyBern

namespace LibPolyBernLH
open DetChain YMChain LibORingBnd LibORingGeo LibRing LibPolyShift LibPolyArith LibPolyBern

section
variable {R : Type} (K : DetChain.CRing R)

/-- (x − l)^k (h − x)^(n−k). -/
def basLH (l h : R) (n k : Nat) : List R :=
  mulL K (powL K [K.neg l, K.one] k) (powL K [h, K.neg K.one] (n - k))

def sumLH (l h : R) (n : Nat) : List R → Nat → List R
  | [], _ => []
  | c :: cs, k => addL K (smulL K c (basLH K l h n k)) (sumLH l h n cs (k + 1))
end

section
variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem basLH_nn (h01 : O.le K.zero K.one) {l h x : R} (h0 : O.le l x) (h1 : O.le x h) (n k : Nat) :
    O.le K.zero (ev K (basLH K l h n k) x) := by
  show O.le K.zero (ev K (mulL K (powL K [K.neg l, K.one] k) (powL K [h, K.neg K.one] (n - k))) x)
  rw [ev_mulL, ev_powL, ev_powL]
  have ex : ev K [K.neg l, K.one] x = K.add x (K.neg l) := by
    show K.add (K.neg l) (K.mul x (K.add K.one (K.mul x K.zero))) = _; lib_ring
  have ey : ev K [h, K.neg K.one] x = K.add h (K.neg x) := by
    show K.add h (K.mul x (K.add (K.neg K.one) (K.mul x K.zero))) = _; lib_ring
  rw [ex, ey]
  have hx : O.le K.zero (K.add x (K.neg l)) := le_congr K O (by lib_ring) rfl (O.add_le_add _ _ _ _ h0 (O.le_refl (K.neg l)))
  have hy : O.le K.zero (K.add h (K.neg x)) := le_congr K O (by lib_ring) rfl (O.add_le_add _ _ _ _ h1 (O.le_refl (K.neg x)))
  exact O.mul_nonneg _ _ (pow_nn K O _ hx h01 k) (pow_nn K O _ hy h01 (n - k))

theorem sumLH_nn (h01 : O.le K.zero K.one) {l h x : R} (h0 : O.le l x) (h1 : O.le x h) (n : Nat) :
    ∀ b k, AllNN K O b → O.le K.zero (ev K (sumLH K l h n b k) x)
  | [], _, _ => O.le_refl _
  | c :: cs, k, ⟨hc, hcs⟩ => by
    show O.le K.zero (ev K (addL K (smulL K c (basLH K l h n k)) (sumLH K l h n cs (k + 1))) x)
    rw [ev_addL, ev_smulL]
    exact le_congr K O (by lib_ring) rfl
      (O.add_le_add _ _ _ _ (O.mul_nonneg _ _ hc (basLH_nn K O h01 h0 h1 n k)) (sumLH_nn h01 h0 h1 n cs (k + 1) hcs))
end

open LibRat LibRatORing LibLDLCheck LibPolyCells

def bchkLH (p b : List Q) (n : Nat) (l h : Q) : Bool := allnn b && eqL (sumLH ratR l h n b 0) p

/-- **Bernstein certificate on [l, h].** -/
theorem bernLH_sound (p b : List Q) (n : Nat) (l h : Q) (hc : bchkLH p b n l h = true) :
    ∀ x, ratO.le l x → ratO.le x h → ratO.le ratR.zero (ev ratR p x) := fun x h0 h1 => by
  rw [← eqL_ev x _ _ (andr _ _ hc)]
  exact sumLH_nn ratR ratO LibQBnd.q01 h0 h1 n b 0 (allnn_sound b (andl _ _ hc))

/-- bisection tree with Bernstein coefficients on the leaves. -/
inductive BernTree where
  | leaf : List Q → BernTree
  | node : Q → BernTree → BernTree → BernTree

def btchk (p : List Q) (n : Nat) : BernTree → Q → Q → Bool
  | BernTree.leaf b, l, h => bchkLH p b n l h
  | BernTree.node m L Rt, l, h => btchk p n L l m && btchk p n Rt m h

/-- **Tree of Bernstein certificates.** -/
theorem btchk_sound (p : List Q) (n : Nat) : ∀ t l h, btchk p n t l h = true →
    ∀ x, ratO.le l x → ratO.le x h → ratO.le ratR.zero (ev ratR p x)
  | BernTree.leaf b, l, h, hc, x, h0, h1 => bernLH_sound p b n l h hc x h0 h1
  | BernTree.node m L Rt, l, h, hc, x, h0, h1 =>
    match ratO.le_total x m with
    | Or.inl hx => btchk_sound p n L l m (andl _ _ hc) x h0 hx
    | Or.inr hx => btchk_sound p n Rt m h (andr _ _ hc) x hx h1

/-- **Comparison p ≤ q.** -/
theorem btle_sound (p q : List Q) (n : Nat) (t : BernTree) (l h : Q) (hc : btchk (subL ratR q p) n t l h = true) :
    ∀ x, ratO.le l x → ratO.le x h → ratO.le (ev ratR p x) (ev ratR q x) := fun x h0 h1 =>
  le_of_sub_nn ratR ratO (by
    have := btchk_sound _ n t l h hc x h0 h1
    rw [ev_subL] at this; exact this)

/-- **Example: (2x − 1)^2 ≥ 0 on [0, 1], split at the double root.** -/
theorem ex_dbl : ∀ x, ratO.le ratR.zero x → ratO.le x ratR.one →
    ratO.le ratR.zero (ev ratR [ratR.one, mkQ (-4) 0, mkQ 4 0] x) :=
  btchk_sound _ 2 (BernTree.node (mkQ 1 1) (BernTree.leaf [mkQ 4 0, ratR.zero, ratR.zero])
    (BernTree.leaf [ratR.zero, ratR.zero, mkQ 4 0])) _ _ rfl

end LibPolyBernLH

#print axioms LibPolyBernLH.basLH_nn
#print axioms LibPolyBernLH.sumLH_nn
#print axioms LibPolyBernLH.bernLH_sound
#print axioms LibPolyBernLH.btchk_sound
#print axioms LibPolyBernLH.btle_sound
#print axioms LibPolyBernLH.ex_dbl
