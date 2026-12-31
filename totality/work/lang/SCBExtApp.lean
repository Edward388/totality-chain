/-
  lang/SCBExtApp — SC_MAP step S4e on the exterior model (Künneth on basis lists). For abelian varieties A, B of
  dimensions g, h, the basis e_s ⊗ e_t of Λ^*(H^1(A)) ⊗ Λ^*(H^1(B)) is indexed by the concatenation s ++ t
  (lang/SCBExtKun), and
      Valid g s, Valid h t  ⇒  Valid (h + g) (s ++ t)                                                (valid_app)
      deg e_(s ++ t) = deg e_s + deg e_t                                                           (deg_app)
      σ(s ++ t) = σ s ++ σ t                                                                       (sig_app)
  so the Künneth basis of A × B is a valid basis of dimension g + h, degrees add, and Poincaré duality of A × B is the
  product of the dualities of A and B.
    valid_app, deg_app, sig_app
  Lean 4 core plus lang/SCBExtDeg; proofs by structural recursion, no axioms.
-/
import lang.SCBExtDeg

namespace SCBExtApp

open SCBExtMul SCBExtEnc SCBExtStar SCBExtDeg

/-- **concatenation of valid lists is valid.** -/
theorem valid_app (h : Nat) (t : List Nat) (ht : Valid h t) : ∀ g s, Valid g s → Valid (h + g) (s ++ t)
  | 0, [], _ => ht
  | 0, _ :: _, hs => False.elim hs
  | _ + 1, [], hs => False.elim hs
  | g + 1, d :: s, hs => by
    have h' : d < 4 ∧ Valid g s := hs
    exact ⟨h'.1, valid_app h t ht g s h'.2⟩

/-- **degrees add.** -/
theorem deg_app (t : List Nat) : ∀ s : List Nat, D (s ++ t) = D s + D t
  | [] => (zadd (D t)).symm
  | a :: s => by
    show dgd a + D (s ++ t) = (dgd a + D s) + D t
    rw [deg_app t s, nadd_assoc]

/-- **Poincaré duality of a product is the product of the dualities.** -/
theorem sig_app (t : List Nat) : ∀ s : List Nat, sig (s ++ t) = sig s ++ sig t
  | [] => rfl
  | a :: s => by
    show sd a :: sig (s ++ t) = sd a :: (sig s ++ sig t)
    rw [sig_app t s]

end SCBExtApp

#print axioms SCBExtApp.valid_app
#print axioms SCBExtApp.deg_app
#print axioms SCBExtApp.sig_app
