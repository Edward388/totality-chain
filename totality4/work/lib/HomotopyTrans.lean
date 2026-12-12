/-
  lib/HomotopyTrans.lean — T46 shared library: chain homotopy is an equivalence relation (notation of lib/CochainMap;
  Htpy f g H G: f x = g x + d0'(H x) + G(d1 x) on [0, n'), all maps in action form).
    htpy_refl    f ≃ f (H, G acting as zero)
    htpy_symm    f ≃ g via (H, G) ⇒ g ≃ f via (H', G') acting as (−H, −G)
    htpy_trans   f ≃ g via (H1, G1), g ≃ h via (H2, G2) ⇒ f ≃ h via (H3, G3) acting as (H1 + H2, G1 + G2)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CochainMap

namespace LibHomotopyTrans
open DetChain LibSemi LibSum LibLegSum LibMat LibModFin LibCochainMap

variable {R : Type} (K : CRing R)

section H
variable (m n n' p' : Nat) (d1 d0' : Nat → Nat → R)

/-- f ≃ g via (H, G). -/
def Htpy (f g H G : Nat → Nat → R) : Prop :=
  ∀ x i, i < n' → mvec (toSemi K) n f x i
    = K.add (mvec (toSemi K) n g x i)
        (K.add (mvec (toSemi K) p' d0' (mvec (toSemi K) n H x) i) (mvec (toSemi K) m G (mvec (toSemi K) n d1 x) i))

theorem htpy_refl (f H G : Nat → Nat → R)
    (hH : ∀ x j, j < p' → mvec (toSemi K) n H x j = K.zero)
    (hG : ∀ y i, i < n' → mvec (toSemi K) m G y i = K.zero) :
    Htpy K m n n' p' d1 d0' f f H G := fun x i hi => by
  rw [mvec_congr K p' d0' _ (vzero K) (fun j hj => hH x j hj) i, mvec_zero, hG _ i hi]; lib_ring

theorem htpy_symm (f g H G H' G' : Nat → Nat → R)
    (hH : ∀ x j, j < p' → mvec (toSemi K) n H' x j = K.neg (mvec (toSemi K) n H x j))
    (hG : ∀ y i, i < n' → mvec (toSemi K) m G' y i = K.neg (mvec (toSemi K) m G y i))
    (h : Htpy K m n n' p' d1 d0' f g H G) : Htpy K m n n' p' d1 d0' g f H' G' := fun x i hi => by
  rw [mvec_congr K p' d0' _ (vneg K (mvec (toSemi K) n H x)) (fun j hj => hH x j hj) i, mvec_neg, hG _ i hi,
    h x i hi]
  lib_ring

theorem htpy_trans (f g h H1 G1 H2 G2 H3 G3 : Nat → Nat → R)
    (hH : ∀ x j, j < p' → mvec (toSemi K) n H3 x j = K.add (mvec (toSemi K) n H1 x j) (mvec (toSemi K) n H2 x j))
    (hG : ∀ y i, i < n' → mvec (toSemi K) m G3 y i = K.add (mvec (toSemi K) m G1 y i) (mvec (toSemi K) m G2 y i))
    (h1 : Htpy K m n n' p' d1 d0' f g H1 G1) (h2 : Htpy K m n n' p' d1 d0' g h H2 G2) :
    Htpy K m n n' p' d1 d0' f h H3 G3 := fun x i hi => by
  rw [mvec_congr K p' d0' _ (vadd K (mvec (toSemi K) n H1 x) (mvec (toSemi K) n H2 x)) (fun j hj => hH x j hj) i,
    mvec_add, hG _ i hi, h1 x i hi, h2 x i hi]
  lib_ring

end H
end LibHomotopyTrans

#print axioms LibHomotopyTrans.htpy_refl
#print axioms LibHomotopyTrans.htpy_symm
#print axioms LibHomotopyTrans.htpy_trans
