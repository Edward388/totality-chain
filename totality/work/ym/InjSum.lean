/-
  ym/InjSum — T27, cycle 31 (S2c, step 2): sums under an injection, in any ordered commutative ring.
    rm, sum_rm          removing one occurrence: Σ_Y g = g(y) + Σ_{rm y Y} g for y ∈ Y
    mem_rm              z ∈ Y, z ≠ y ⇒ z ∈ rm y Y
    sum_nn              g ≥ 0 ⇒ Σ_Y g ≥ 0
    inj_le              φ : X → Y injective on a duplicate-free X, g ≥ 0  ⇒  Σ_{x ∈ X} g(φ x) ≤ Σ_{y ∈ Y} g(y)
  For S2c: X = masks with ∂S = W, φ(S) = (component of S through W, the rest), g(C, R) = t^|C| t^|R|.
  Lean 4 core only, proofs by hand, no axioms.
-/
import YMChain
import FiniteRecChain

namespace InjSum

open YMChain

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def rm {B : Type} [DecidableEq B] (y : B) : List B → List B
  | [] => []
  | z :: Y => if z = y then Y else z :: rm y Y

theorem sum_rm {B : Type} [DecidableEq B] (g : B → R) (y : B) : ∀ Y : List B, memL y Y → sumK K g Y = K.add (g y) (sumK K g (rm y Y))
  | [], h => absurd h id
  | z :: Y, h => by
    by_cases hz : z = y
    · show K.add (g z) (sumK K g Y) = K.add (g y) (sumK K g (if z = y then Y else z :: rm y Y))
      rw [FiniteRecChain.ite_pos' _ _ hz, hz]
    · have hY : memL y Y := by
        rcases h with e | e
        · exact absurd e.symm hz
        · exact e
      show K.add (g z) (sumK K g Y) = K.add (g y) (sumK K g (if z = y then Y else z :: rm y Y))
      rw [FiniteRecChain.ite_neg' _ _ hz, sum_rm g y Y hY]
      show K.add (g z) (K.add (g y) (sumK K g (rm y Y))) = K.add (g y) (K.add (g z) (sumK K g (rm y Y)))
      rw [← K.add_assoc, ← K.add_assoc, K.add_comm (g z)]

theorem mem_rm {B : Type} [DecidableEq B] (y z : B) (hzy : z ≠ y) : ∀ Y : List B, memL z Y → memL z (rm y Y)
  | [], h => h
  | w :: Y, h => by
    by_cases hw : w = y
    · show memL z (if w = y then Y else w :: rm y Y)
      rw [FiniteRecChain.ite_pos' _ _ hw]
      rcases h with e | e
      · exact absurd (e.trans hw) hzy
      · exact e
    · show memL z (if w = y then Y else w :: rm y Y)
      rw [FiniteRecChain.ite_neg' _ _ hw]
      rcases h with e | e
      · exact Or.inl e
      · exact Or.inr (mem_rm y z hzy Y e)

theorem sum_nn {B : Type} (g : B → R) (hg : ∀ y, O.le K.zero (g y)) : ∀ Y : List B, O.le K.zero (sumK K g Y)
  | [] => O.le_refl _
  | y :: Y => by
    have := O.add_le_add _ _ _ _ (hg y) (sum_nn g hg Y)
    rw [K.zero_add] at this
    exact this

theorem inj_le {A B : Type} [DecidableEq B] (g : B → R) (hg : ∀ y, O.le K.zero (g y)) (φ : A → B) :
    ∀ (X : List A) (Y : List B), distinctL X → (∀ x, memL x X → memL (φ x) Y) →
      (∀ x x', memL x X → memL x' X → φ x = φ x' → x = x') →
      O.le (sumK K (fun x => g (φ x)) X) (sumK K g Y)
  | [], Y, _, _, _ => sum_nn K O g hg Y
  | x :: X, Y, hd, hm, hi => by
    have hx : memL (φ x) Y := hm x (Or.inl rfl)
    rw [sum_rm K g (φ x) Y hx]
    show O.le (K.add (g (φ x)) (sumK K (fun x => g (φ x)) X)) _
    apply O.add_le_add _ _ _ _ (O.le_refl _)
    refine inj_le g hg φ X (rm (φ x) Y) hd.2 (fun x' hx' => ?_) (fun a b ha hb e => hi a b (Or.inr ha) (Or.inr hb) e)
    apply mem_rm (φ x) (φ x') _ Y (hm x' (Or.inr hx'))
    intro e
    have : x' = x := hi x' x (Or.inr hx') (Or.inl rfl) e
    rw [this] at hx'
    exact hd.1 hx'

end InjSum

#print axioms InjSum.rm
#print axioms InjSum.sum_rm
#print axioms InjSum.mem_rm
#print axioms InjSum.sum_nn
#print axioms InjSum.inj_le
