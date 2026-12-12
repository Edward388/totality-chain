/-
  T333 piece Mot32. found/Mot32 -- Serre's intersection formula for the two coordinate axes of the
  plane (definition ladder toward the standard conjectures and motives).

  The Koszul complex of x_0, x_1 is 0 -> O -> O^2 -> O -> 0 with maps c |-> (x_1 c, - x_0 c) and
  (a, b) |-> x_0 a + x_1 b. Its homology computes Tor_i(O/(x_0), O/(x_1)). The last map is
  injective (kos_inj: x_1 c = 0 gives c = 0, since multiplying by x_1 shifts normalised exponents
  without merging terms), so Tor_2 = 0 (H2Zero); the middle is exact by Mot31.kos_exact, so
  Tor_1 = 0 (H1Zero). Hence the alternating sum of the lengths of the Tor_i is the length of
  Tor_0 = O/(x_0, x_1), which is the simple intersection multiplicity 1 (Mot29.axes_mult): Serre's
  formula agrees with the simple multiplicity for the axes (serre_axes).
    * H1Zero, H2Zero, SerreChi;
    * kos_inj, h1_axes, h2_axes, serre_axes.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Mot31

namespace Found.Mot32

open DetChain (CRing)
open Found.Mot1 (Fld Mon Pol PEq addP addV mulP coeff natEqL)
open Found.Mot10 (negP)
open Found.Mot11 (natEqL_eq natEqL_refl)
open Found.Mot19 (normP PEqN)
open Found.Mot28 (IMult imult_unique)
open Found.Mot31 (Nm NmP x0 x1 g1 g1_sh nrm_sh1 coeff_x1 coeff_shift nmP_shift nmP_normP normP_id nmP_coeff kos_exact)

section
variable {R : Type} (K : CRing R)

/-- Multiplication by x_1 is injective up to trailing zeros. -/
theorem kos_inj (c : Pol R) (h : PEqN K (mulP K (x1 K) c) []) : PEqN K c [] := by
  have hC := nmP_normP c
  have en : normP (mulP K (x1 K) c) = mulP K (x1 K) (normP c) := by
    rw [Found.Mot19.normP_mul K c]
    exact normP_id (mulP K (x1 K) (normP c)) (nmP_shift K [0, 1] nrm_sh1 _ hC)
  intro m
  show coeff K m (normP c) = K.zero
  cases hn : natEqL (Found.Mot19.nrm m) m with
  | false =>
    refine nmP_coeff K m (fun q => ?_) _ hC
    rw [q, natEqL_refl] at hn
    exact Bool.noConfusion hn
  | true =>
    have hm : Nm m := natEqL_eq _ _ hn
    have q := h (addV [0, 1] m)
    rw [en, coeff_x1, coeff_shift K [0, 1] g1 g1_sh m hm _ hC] at q
    exact q

/-- Tor_1 of the axes vanishes: the Koszul complex is exact in the middle. -/
def H1Zero : Prop := forall a b : Pol R, PEqN K (addP (mulP K (x0 K) a) (mulP K (x1 K) b)) [] ->
  Exists fun c : Pol R => PEqN K a (mulP K (x1 K) c) /\ PEqN K b (negP K (mulP K (x0 K) c))

/-- Tor_2 of the axes vanishes: c |-> (x_1 c, - x_0 c) is injective. -/
def H2Zero : Prop := forall c : Pol R, PEqN K (mulP K (x1 K) c) [] -> PEqN K c []

theorem h1_axes : H1Zero K := kos_exact K
theorem h2_axes : H2Zero K := kos_inj K

end

section
variable {R : Type} (F : Fld R)

/-- Serre's alternating sum for the axes, given the lengths of Tor_0, Tor_1, Tor_2 (as a
    difference of two naturals: even minus odd). -/
def SerreChi (l0 l1 l2 : Nat) : Nat × Nat := (l0 + l2, l1)

/-- For the coordinate axes: Tor_1 = Tor_2 = 0, so Serre's sum is the length of Tor_0, which is
    the simple intersection multiplicity 1. -/
theorem serre_axes : H1Zero F.toCRing /\ H2Zero F.toCRing /\
    IMult F [[(F.one, [1])]] [[(F.one, [0, 1])]] 2 1 /\ SerreChi 1 0 0 = (1, 0) :=
  And.intro (h1_axes F.toCRing) (And.intro (h2_axes F.toCRing) (And.intro (Found.Mot29.axes_mult F) rfl))

end

end Found.Mot32

#print axioms Found.Mot32.kos_inj
#print axioms Found.Mot32.h1_axes
#print axioms Found.Mot32.h2_axes
#print axioms Found.Mot32.serre_axes
