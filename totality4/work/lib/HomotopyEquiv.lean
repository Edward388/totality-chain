/-
  lib/HomotopyEquiv.lean — T46 shared library: functoriality of induced maps on cohomology and
  chain homotopy equivalences (notation of lib/CochainMap: a spot R^p →d0 R^n →d1 R^m).
    coh_comp        h acting as g ∘ f ⇒ h_*[x] = g_*(f_*[x])
    coh_id          a matrix acting as the identity induces the identity on classes
    heq_inj         g f ≃ id_A and g a chain map on coboundaries ⇒ f_* is injective: [f x] = 0 ⇒ [x] = 0
    heq_surj        f g ≃ id_B and g a chain map on cocycles ⇒ f_* is onto: every class [y] is f_*[g y]
  Homotopies are given in action form: g(f x) = x + d0 H x + G d1 x on [0, n).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CochainMap

namespace LibHomotopyEquiv
open DetChain LibSemi LibSum LibLegSum LibMat LibModFin LibCochainMap

variable {R : Type} (K : CRing R)

/-- **(g ∘ f)_* = g_* ∘ f_*** on representatives. -/
theorem coh_comp (na nb nc pc : Nat) (d0 f g h : Nat → Nat → R)
    (hh : ∀ x i, i < nc → mvec (toSemi K) na h x i = mvec (toSemi K) nb g (mvec (toSemi K) na f x) i)
    (x : Nat → R) : CohEq K nc pc d0 (mvec (toSemi K) na h x) (mvec (toSemi K) nb g (mvec (toSemi K) na f x)) :=
  (cobd_sub K nc pc d0).congr _ _ (fun i hi => by
    show K.zero = K.add (mvec (toSemi K) na h x i) (K.neg (mvec (toSemi K) nb g (mvec (toSemi K) na f x) i))
    rw [hh x i hi]; lib_ring) (cobd_sub K nc pc d0).zero

/-- **id_* = id.** -/
theorem coh_id (n p : Nat) (d0 I : Nat → Nat → R) (hI : ∀ x i, i < n → mvec (toSemi K) n I x i = x i)
    (x : Nat → R) : CohEq K n p d0 (mvec (toSemi K) n I x) x :=
  (cobd_sub K n p d0).congr _ _ (fun i hi => by
    show K.zero = K.add (mvec (toSemi K) n I x i) (K.neg (x i))
    rw [hI x i hi]; lib_ring) (cobd_sub K n p d0).zero

/-- **f_* is injective** when g f ≃ id_A (A: R^pa →e0 R^na →e1 R^ma; B: R^pb →d0 R^nb) and g maps coboundaries
    of B to coboundaries of A (square e0 g0 = g d0). -/
theorem heq_inj (ma na pa nb pb : Nat) (e0 e1 d0 f g g0 H G : Nat → Nat → R)
    (sqg : ∀ v i, i < na → mvec (toSemi K) pa e0 (mvec (toSemi K) pb g0 v) i
      = mvec (toSemi K) nb g (mvec (toSemi K) pb d0 v) i)
    (hgf : ∀ x i, i < na → mvec (toSemi K) nb g (mvec (toSemi K) na f x) i
      = K.add (x i) (K.add (mvec (toSemi K) pa e0 (mvec (toSemi K) na H x) i)
          (mvec (toSemi K) ma G (mvec (toSemi K) na e1 x) i)))
    (x : Nat → R) (hx : Cocyc K ma na e1 x) (h0 : Cobd K nb pb d0 (mvec (toSemi K) na f x)) :
    Cobd K na pa e0 x := by
  have t := cobd_map K nb pb na pa d0 e0 g0 g sqg _ h0
  have u : Cobd K na pa e0 (mvec (toSemi K) pa e0 (mvec (toSemi K) na H x)) := ⟨_, fun _ _ => rfl⟩
  refine (cobd_sub K na pa e0).congr _ _ (fun i hi => ?_) (sub_sub K (cobd_sub K na pa e0) _ _ t u)
  show K.add (mvec (toSemi K) nb g (mvec (toSemi K) na f x) i)
      (K.neg (mvec (toSemi K) pa e0 (mvec (toSemi K) na H x) i)) = x i
  rw [hgf x i hi, after_cocyc K ma na e1 G x hx i]; lib_ring

/-- **f_* is onto** when f g ≃ id_B (B: R^pb →d0 R^nb →d1 R^mb) and g maps cocycles of B to cocycles of A
    (square e1 g = g2 d1): for a cocycle y, g y is a cocycle and f (g y) ≡ y. -/
theorem heq_surj (mb nb pb ma na : Nat) (d0 d1 e1 f g g2 H G : Nat → Nat → R)
    (sqg : ∀ y i, i < ma → mvec (toSemi K) na e1 (mvec (toSemi K) nb g y) i
      = mvec (toSemi K) mb g2 (mvec (toSemi K) nb d1 y) i)
    (hfg : ∀ y i, i < nb → mvec (toSemi K) na f (mvec (toSemi K) nb g y) i
      = K.add (y i) (K.add (mvec (toSemi K) pb d0 (mvec (toSemi K) nb H y) i)
          (mvec (toSemi K) mb G (mvec (toSemi K) nb d1 y) i)))
    (y : Nat → R) (hy : Cocyc K mb nb d1 y) :
    Cocyc K ma na e1 (mvec (toSemi K) nb g y) ∧
      CohEq K nb pb d0 (mvec (toSemi K) na f (mvec (toSemi K) nb g y)) y :=
  ⟨cocyc_map K mb nb ma na d1 e1 g g2 sqg y hy,
   ⟨mvec (toSemi K) nb H y, fun i hi => by
     show mvec (toSemi K) pb d0 (mvec (toSemi K) nb H y) i
       = K.add (mvec (toSemi K) na f (mvec (toSemi K) nb g y) i) (K.neg (y i))
     rw [hfg y i hi, after_cocyc K mb nb d1 G y hy i]; lib_ring⟩⟩

end LibHomotopyEquiv

#print axioms LibHomotopyEquiv.coh_comp
#print axioms LibHomotopyEquiv.coh_id
#print axioms LibHomotopyEquiv.heq_inj
#print axioms LibHomotopyEquiv.heq_surj
