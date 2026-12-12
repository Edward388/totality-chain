/-
  lib/CupDescend.lean — T46 shared library: a product of cochains satisfying a Leibniz rule
  d(x·y) = (dx)·y + s·x·(dy)  (s·s = 1, e.g. s = (−1)^deg x) descends to cohomology.
  Spots: A_p (dim na, d in e0 : R^pa → R^na, d out e1 : R^na → R^ma), B_q (nb; f0 from pb, f1 to mb),
  C_(p+q) (nc; g0 from pc, g1 to mc). Products are arbitrary functions (Nat → R) → (Nat → R) → (Nat → R).
    cup_cocyc        cocycle · cocycle is a cocycle
    cup_cobd_left    coboundary · cocycle is a coboundary
    cup_cobd_right   cocycle · coboundary is a coboundary
    cup_desc         x ≡ x', y ≡ y' (cocycles) ⇒ x·y ≡ x'·y'   (the cup product on H is well defined)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CochainMap

namespace LibCupDescend
open DetChain LibSemi LibSum LibLegSum LibMat LibModFin LibCochainMap

variable {R : Type} (K : CRing R)

/-- **cocycle · cocycle is a cocycle.** -/
theorem cup_cocyc (mc nc ma na mb nb : Nat) (e1 f1 g1 : Nat → Nat → R)
    (mu mu1 mu2 : (Nat → R) → (Nat → R) → (Nat → R)) (s : R)
    (hL : ∀ x y i, i < mc → mvec (toSemi K) nc g1 (mu x y) i
      = K.add (mu1 (mvec (toSemi K) na e1 x) y i) (K.mul s (mu2 x (mvec (toSemi K) nb f1 y) i)))
    (h1 : ∀ z y i, VEq ma z (vzero K) → mu1 z y i = K.zero)
    (h2 : ∀ x z i, VEq mb z (vzero K) → mu2 x z i = K.zero)
    (x y : Nat → R) (hx : Cocyc K ma na e1 x) (hy : Cocyc K mb nb f1 y) : Cocyc K mc nc g1 (mu x y) :=
  fun i hi => by
    show mvec (toSemi K) nc g1 (mu x y) i = K.zero
    rw [hL x y i hi, h1 _ y i hx, h2 x _ i hy]; lib_ring

/-- **coboundary · cocycle is a coboundary** (Leibniz one degree lower: d(u·y) = (du)·y + s·u·(dy)). -/
theorem cup_cobd_left (nc pc na pa mb nb : Nat) (e0 f1 g0 : Nat → Nat → R)
    (mu mu' mu'' : (Nat → R) → (Nat → R) → (Nat → R)) (s : R)
    (hL : ∀ u y i, i < nc → mvec (toSemi K) pc g0 (mu' u y) i
      = K.add (mu (mvec (toSemi K) pa e0 u) y i) (K.mul s (mu'' u (mvec (toSemi K) nb f1 y) i)))
    (hz : ∀ u z i, VEq mb z (vzero K) → mu'' u z i = K.zero)
    (hc : ∀ x x' y i, VEq na x x' → mu x y i = mu x' y i)
    (x y : Nat → R) (hx : Cobd K na pa e0 x) (hy : Cocyc K mb nb f1 y) : Cobd K nc pc g0 (mu x y) := by
  obtain ⟨u, hu⟩ := hx
  exact ⟨mu' u y, fun i hi => by
    rw [hL u y i hi, hz u _ i hy, hc _ x y i hu]; lib_ring⟩

/-- **cocycle · coboundary is a coboundary** (Leibniz d(x·v) = (dx)·v + s·x·(dv), s·s = 1). -/
theorem cup_cobd_right (nc pc ma na nb pb : Nat) (e1 f0 g0 : Nat → Nat → R)
    (mu mu3 mu4 : (Nat → R) → (Nat → R) → (Nat → R)) (s : R) (hs : K.mul s s = K.one)
    (hR : ∀ x v i, i < nc → mvec (toSemi K) pc g0 (mu3 x v) i
      = K.add (mu4 (mvec (toSemi K) na e1 x) v i) (K.mul s (mu x (mvec (toSemi K) pb f0 v) i)))
    (hz : ∀ z v i, VEq ma z (vzero K) → mu4 z v i = K.zero)
    (hc : ∀ x y y' i, VEq nb y y' → mu x y i = mu x y' i)
    (x y : Nat → R) (hx : Cocyc K ma na e1 x) (hy : Cobd K nb pb f0 y) : Cobd K nc pc g0 (mu x y) := by
  obtain ⟨v, hv⟩ := hy
  refine ⟨vsmul K s (mu3 x v), fun i hi => ?_⟩
  rw [mvec_smul, hR x v i hi, hz _ v i hx, hc x _ y i hv]
  have q : K.mul s (K.add K.zero (K.mul s (mu x y i))) = K.mul (K.mul s s) (mu x y i) := by lib_ring
  rw [q, hs]; lib_ring

/-- **The product descends to cohomology classes**: x ≡ x' (mod im e0), y ≡ y' (mod im f0), x', y cocycles
    ⇒ x·y ≡ x'·y' (mod im g0). -/
theorem cup_desc (nc pc ma na pa mb nb pb : Nat) (e0 e1 f0 f1 g0 : Nat → Nat → R)
    (mu mu' mu'' mu3 mu4 : (Nat → R) → (Nat → R) → (Nat → R)) (s : R) (hs : K.mul s s = K.one)
    (hL : ∀ u y i, i < nc → mvec (toSemi K) pc g0 (mu' u y) i
      = K.add (mu (mvec (toSemi K) pa e0 u) y i) (K.mul s (mu'' u (mvec (toSemi K) nb f1 y) i)))
    (hz : ∀ u z i, VEq mb z (vzero K) → mu'' u z i = K.zero)
    (hR : ∀ x v i, i < nc → mvec (toSemi K) pc g0 (mu3 x v) i
      = K.add (mu4 (mvec (toSemi K) na e1 x) v i) (K.mul s (mu x (mvec (toSemi K) pb f0 v) i)))
    (hz' : ∀ z v i, VEq ma z (vzero K) → mu4 z v i = K.zero)
    (hc : ∀ x x' y i, VEq na x x' → mu x y i = mu x' y i)
    (hc' : ∀ x y y' i, VEq nb y y' → mu x y i = mu x y' i)
    (hsub1 : ∀ x x' y i, mu (vadd K x (vneg K x')) y i = K.add (mu x y i) (K.neg (mu x' y i)))
    (hsub2 : ∀ x y y' i, mu x (vadd K y (vneg K y')) i = K.add (mu x y i) (K.neg (mu x y' i)))
    (x x' y y' : Nat → R) (hxx : CohEq K na pa e0 x x') (hyy : CohEq K nb pb f0 y y')
    (hx' : Cocyc K ma na e1 x') (hy : Cocyc K mb nb f1 y) :
    CohEq K nc pc g0 (mu x y) (mu x' y') := by
  have t1 := cup_cobd_left K nc pc na pa mb nb e0 f1 g0 mu mu' mu'' s hL hz hc _ y hxx hy
  have t2 := cup_cobd_right K nc pc ma na nb pb e1 f0 g0 mu mu3 mu4 s hs hR hz' hc' x' _ hx' hyy
  refine (cobd_sub K nc pc g0).congr _ _ (fun i _ => ?_) ((cobd_sub K nc pc g0).add _ _ t1 t2)
  show K.add (mu (vadd K x (vneg K x')) y i) (mu x' (vadd K y (vneg K y')) i)
    = K.add (mu x y i) (K.neg (mu x' y' i))
  rw [hsub1, hsub2]; lib_ring

end LibCupDescend

#print axioms LibCupDescend.cup_cocyc
#print axioms LibCupDescend.cup_cobd_left
#print axioms LibCupDescend.cup_cobd_right
#print axioms LibCupDescend.cup_desc
