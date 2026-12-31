/-
  lib/KunnethMap.lean — T46 shared library: the cross product H^p(A) × H^q(B) → H^(p+q)(A ⊗ B) is well defined.
  A: R^pa →dA0 R^na →dA1 R^ma,  B: R^pb →dB0 R^nb →dB1 R^mb;  the total differential is D = d_A ⊗ 1 + s·1 ⊗ d_B
  (s·s = 1). A doubly indexed X on [0, na) × [0, nb) is a total coboundary (TotCobd) if X = (dA0 ⊗ 1)U + s(1 ⊗ dB0)V
  where the other components of D(U + V) vanish: (1 ⊗ dB1)U = 0 and (dA1 ⊗ 1)V = 0.
    tot_zero, tot_add, tot_neg, tot_congr   total coboundaries form a submodule
    cross_cobd_l     (dA0 u) ⊗ y with y a cocycle is a total coboundary
    cross_cobd_r     x ⊗ (dB0 v) with x a cocycle is a total coboundary
    cross_desc       x ≡ x', y ≡ y' (x', y cocycles) ⇒ x ⊗ y − x' ⊗ y' is a total coboundary
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TensorCx
import lib.CochainMap

namespace LibKunnethMap
open DetChain LibSemi LibSum LibLegSum LibMat LibModFin LibKronVec LibTensorCx LibCochainMap

variable {R : Type} (K : CRing R)

/-- X is a total coboundary in bidegree (p, q). -/
def TotCobd (na nb pa pb ma mb : Nat) (dA0 dA1 dB0 dB1 : Nat → Nat → R) (s : R) (X : Nat → Nat → R) : Prop :=
  ∃ U V : Nat → Nat → R,
    (∀ i k, i < na → k < nb → X i k = K.add (lapp K pa dA0 U i k) (K.mul s (rapp K pb dB0 V i k))) ∧
    (∀ i k, i < pa → k < mb → rapp K nb dB1 U i k = K.zero) ∧
    (∀ i k, i < ma → k < pb → lapp K na dA1 V i k = K.zero)

theorem lapp_zero (n : Nat) (A : Nat → Nat → R) (i k : Nat) : lapp K n A (fun _ _ => K.zero) i k = K.zero :=
  mvec_zero K n A i
theorem rapp_zero (n : Nat) (B : Nat → Nat → R) (i k : Nat) : rapp K n B (fun _ _ => K.zero) i k = K.zero :=
  mvec_zero K n B k

theorem lapp_add (n : Nat) (A : Nat → Nat → R) (X Y : Nat → Nat → R) (i k : Nat) :
    lapp K n A (fun a b => K.add (X a b) (Y a b)) i k = K.add (lapp K n A X i k) (lapp K n A Y i k) :=
  mvec_add K n A (fun j => X j k) (fun j => Y j k) i
theorem rapp_add (n : Nat) (B : Nat → Nat → R) (X Y : Nat → Nat → R) (i k : Nat) :
    rapp K n B (fun a b => K.add (X a b) (Y a b)) i k = K.add (rapp K n B X i k) (rapp K n B Y i k) :=
  mvec_add K n B (fun l => X i l) (fun l => Y i l) k
theorem lapp_neg (n : Nat) (A : Nat → Nat → R) (X : Nat → Nat → R) (i k : Nat) :
    lapp K n A (fun a b => K.neg (X a b)) i k = K.neg (lapp K n A X i k) :=
  mvec_neg K n A (fun j => X j k) i
theorem rapp_neg (n : Nat) (B : Nat → Nat → R) (X : Nat → Nat → R) (i k : Nat) :
    rapp K n B (fun a b => K.neg (X a b)) i k = K.neg (rapp K n B X i k) :=
  mvec_neg K n B (fun l => X i l) k

section Tot
variable (na nb pa pb ma mb : Nat) (dA0 dA1 dB0 dB1 : Nat → Nat → R) (s : R)

theorem tot_zero : TotCobd K na nb pa pb ma mb dA0 dA1 dB0 dB1 s (fun _ _ => K.zero) :=
  ⟨fun _ _ => K.zero, fun _ _ => K.zero,
   fun i k _ _ => by
     show K.zero = K.add (lapp K pa dA0 (fun _ _ => K.zero) i k) (K.mul s (rapp K pb dB0 (fun _ _ => K.zero) i k))
     rw [lapp_zero, rapp_zero]; lib_ring,
   fun i k _ _ => rapp_zero K nb dB1 i k, fun i k _ _ => lapp_zero K na dA1 i k⟩

theorem tot_add (X Y : Nat → Nat → R) (hX : TotCobd K na nb pa pb ma mb dA0 dA1 dB0 dB1 s X)
    (hY : TotCobd K na nb pa pb ma mb dA0 dA1 dB0 dB1 s Y) :
    TotCobd K na nb pa pb ma mb dA0 dA1 dB0 dB1 s (fun a b => K.add (X a b) (Y a b)) := by
  obtain ⟨U, V, h1, h2, h3⟩ := hX
  obtain ⟨U', V', h1', h2', h3'⟩ := hY
  refine ⟨fun a b => K.add (U a b) (U' a b), fun a b => K.add (V a b) (V' a b), fun i k hi hk => ?_,
    fun i k hi hk => ?_, fun i k hi hk => ?_⟩
  · show K.add (X i k) (Y i k) = _
    rw [lapp_add, rapp_add, h1 i k hi hk, h1' i k hi hk]; lib_ring
  · rw [rapp_add, h2 i k hi hk, h2' i k hi hk]; lib_ring
  · rw [lapp_add, h3 i k hi hk, h3' i k hi hk]; lib_ring

theorem tot_neg (X : Nat → Nat → R) (hX : TotCobd K na nb pa pb ma mb dA0 dA1 dB0 dB1 s X) :
    TotCobd K na nb pa pb ma mb dA0 dA1 dB0 dB1 s (fun a b => K.neg (X a b)) := by
  obtain ⟨U, V, h1, h2, h3⟩ := hX
  refine ⟨fun a b => K.neg (U a b), fun a b => K.neg (V a b), fun i k hi hk => ?_,
    fun i k hi hk => ?_, fun i k hi hk => ?_⟩
  · show K.neg (X i k) = _
    rw [lapp_neg, rapp_neg, h1 i k hi hk]; lib_ring
  · rw [rapp_neg, h2 i k hi hk]; lib_ring
  · rw [lapp_neg, h3 i k hi hk]; lib_ring

theorem tot_congr (X Y : Nat → Nat → R) (h : ∀ i k, i < na → k < nb → X i k = Y i k)
    (hX : TotCobd K na nb pa pb ma mb dA0 dA1 dB0 dB1 s X) : TotCobd K na nb pa pb ma mb dA0 dA1 dB0 dB1 s Y := by
  obtain ⟨U, V, h1, h2, h3⟩ := hX
  exact ⟨U, V, fun i k hi hk => (h i k hi hk).symm.trans (h1 i k hi hk), h2, h3⟩

/-- **(dA0 u) ⊗ y, y a cocycle, is a total coboundary.** -/
theorem cross_cobd_l (x y : Nat → R) (hx : Cobd K na pa dA0 x) (hy : Cocyc K mb nb dB1 y) :
    TotCobd K na nb pa pb ma mb dA0 dA1 dB0 dB1 s (tens K x y) := by
  obtain ⟨u, hu⟩ := hx
  refine ⟨tens K u y, fun _ _ => K.zero, fun i k hi _ => ?_, fun i k _ hk => tens_cocyc_r K mb nb dB1 u y hy i k hk,
    fun i k _ _ => lapp_zero K na dA1 i k⟩
  rw [lapp_tens, rapp_zero, hu i hi]
  show K.mul (x i) (y k) = K.add (K.mul (x i) (y k)) (K.mul s K.zero); lib_ring

/-- **x ⊗ (dB0 v), x a cocycle, is a total coboundary** (s·s = 1). -/
theorem cross_cobd_r (hs : K.mul s s = K.one) (x y : Nat → R) (hx : Cocyc K ma na dA1 x) (hy : Cobd K nb pb dB0 y) :
    TotCobd K na nb pa pb ma mb dA0 dA1 dB0 dB1 s (tens K x y) := by
  obtain ⟨v, hv⟩ := hy
  refine ⟨fun _ _ => K.zero, tens K (vsmul K s x) v, fun i k _ hk => ?_, fun i k _ _ => rapp_zero K nb dB1 i k,
    fun i k hi _ => ?_⟩
  · rw [lapp_zero, rapp_tens, hv k hk]
    show K.mul (x i) (y k) = K.add K.zero (K.mul s (K.mul (K.mul s (x i)) (y k)))
    have q : K.add K.zero (K.mul s (K.mul (K.mul s (x i)) (y k))) = K.mul (K.mul s s) (K.mul (x i) (y k)) := by lib_ring
    rw [q, hs]; lib_ring
  · rw [lapp_tens, mvec_smul, hx i hi]; lib_ring

/-- **The cross product is well defined on classes.** -/
theorem cross_desc (hs : K.mul s s = K.one) (x x' y y' : Nat → R)
    (hxx : CohEq K na pa dA0 x x') (hyy : CohEq K nb pb dB0 y y')
    (hx' : Cocyc K ma na dA1 x') (hy : Cocyc K mb nb dB1 y) :
    TotCobd K na nb pa pb ma mb dA0 dA1 dB0 dB1 s
      (fun i k => K.add (K.mul (x i) (y k)) (K.neg (K.mul (x' i) (y' k)))) := by
  have t := tot_add K na nb pa pb ma mb dA0 dA1 dB0 dB1 s _ _
    (cross_cobd_l K na nb pa pb ma mb dA0 dA1 dB0 dB1 s _ y hxx hy)
    (cross_cobd_r K na nb pa pb ma mb dA0 dA1 dB0 dB1 s hs x' _ hx' hyy)
  refine tot_congr K na nb pa pb ma mb dA0 dA1 dB0 dB1 s _ _ (fun i k _ _ => ?_) t
  show K.add (K.mul (K.add (x i) (K.neg (x' i))) (y k)) (K.mul (x' i) (K.add (y k) (K.neg (y' k))))
    = K.add (K.mul (x i) (y k)) (K.neg (K.mul (x' i) (y' k)))
  lib_ring

end Tot

end LibKunnethMap

#print axioms LibKunnethMap.tot_zero
#print axioms LibKunnethMap.tot_add
#print axioms LibKunnethMap.tot_neg
#print axioms LibKunnethMap.tot_congr
#print axioms LibKunnethMap.cross_cobd_l
#print axioms LibKunnethMap.cross_cobd_r
#print axioms LibKunnethMap.cross_desc

#print axioms LibKunnethMap.lapp_zero
#print axioms LibKunnethMap.rapp_zero
#print axioms LibKunnethMap.lapp_add
#print axioms LibKunnethMap.rapp_add
#print axioms LibKunnethMap.lapp_neg
#print axioms LibKunnethMap.rapp_neg
