/-
  ym/TwBare — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 102): the comparison of neighbours without an exponential.
  In ym/TwDefc, ym/TwRule and ym/TwChop the weights are compared with E(q), E an exact exponential on an ordered commutative ring.  The rational numbers have no
  such E, so those statements cannot be used directly for the rational kernel of the box.  Here only the weights themselves occur.
    two      if 2 P_0 (1 + r) ≤ J_1 (P_1 ∘ T_1) + J_2 (P_1 ∘ T_2) at every point, I(J_i (P_1 ∘ T_i)) ≤ I(P_1) + η and - d I(P_0) ≤ I(P_0 r), then
             (1 - d) I(P_0) ≤ I(P_1) + η
    Nbr      the statement for two neighbouring points (OPEN for the box): two copies, the end points exchanged, two maps T_i with densities J_i ≥ 0 not asked
             for, r the gain or loss at a point.  Where the fields are large r = - 1 is allowed, so the cut-off is a part of d
    nbr      **Nbr with 1 - d' ≤ 1 - d - ε gives V(x,y)² ≥ (1 - d') V(x,x) V(y,y)**
    dist     **so for the kernel of n + 1 steps over the rationals: neighbours on a path give the overlap of its end points**, by ym/SliceFin.ker and
             ym/SliceAng.ang.  Hypotheses left: Nbr, the products of the weights ≥ 0, the diagonal > 0
  Lean 4 core only, no axioms.
-/
import ym.SliceFin

namespace TwBare

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP HaarGenI SliceKer SliceTri
open SU2Char (cN)
open YMChain (ORing)
open UVRec (of_cert to_sub nn_add)
open GaussLoss (tw)
open GaussSum (sm)
open SlabInt (iL)
open SliceGp (Un)
open LinkInv (wn ln wn_nn)
open ChiExp (Exa)
open TwEven (Itg)
open TwHops (I2)
open TwRule (Fs)
open SliceFin (Wv)

section
variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- **two changes of the variables, weights only** -/
theorem two {X : Type} {I : (X → R) → R} (hI : Itg K O X I) (half : R) (h0 : O.le K.zero half) (hh : K.mul (tw K) half = K.one) (P0 P1 r A1 A2 : X → R) (d η : R)
    (pt : ∀ x, O.le (K.mul (tw K) (K.mul (P0 x) (K.add K.one (r x)))) (K.add (A1 x) (A2 x))) (a1 : O.le (I A1) (K.add (I P1) η)) (a2 : O.le (I A2) (K.add (I P1) η))
    (mn : O.le (K.mul (K.neg d) (I P0)) (I (fun x => K.mul (P0 x) (r x)))) : O.le (K.mul (K.add K.one (K.neg d)) (I P0)) (K.add (I P1) η) := by
  have a := hI.mo _ _ pt
  rw [hI.ml, hI.ad] at a
  have e : I (fun x => K.mul (P0 x) (K.add K.one (r x))) = K.add (I P0) (I (fun x => K.mul (P0 x) (r x))) :=
    (TwHops.cg K O hI (fun x => K.mul (P0 x) (K.add K.one (r x))) (fun x => K.add (P0 x) (K.mul (P0 x) (r x))) (fun x => by
      show K.mul (P0 x) (K.add K.one (r x)) = K.add (P0 x) (K.mul (P0 x) (r x))
      generalize P0 x = b
      generalize r x = c
      lib_ring)).trans (hI.ad _ _)
  rw [e] at a
  revert a a1 a2 mn
  generalize I (fun x => K.mul (P0 x) (r x)) = z
  generalize I P0 = u
  generalize I P1 = v
  generalize I A1 = s
  generalize I A2 = t
  intro a1 a2 mn a
  have b := nn_add K O _ _ (O.mul_nonneg _ _ h0 (nn_add K O _ _ (nn_add K O _ _ (to_sub K O _ _ a) (to_sub K O _ _ a1)) (to_sub K O _ _ a2))) (to_sub K O _ _ mn)
  refine of_cert K O _ _ _ b ?_
  have f : K.add (K.mul half (K.add (K.add (K.add (K.add s t) (K.neg (K.mul (tw K) (K.add u z)))) (K.add (K.add v η) (K.neg s))) (K.add (K.add v η) (K.neg t))))
      (K.add z (K.neg (K.mul (K.neg d) u))) = K.add (K.mul (K.mul (tw K) half) (K.add (K.add v η) (K.neg (K.add u z)))) (K.add z (K.mul d u)) := by
    unfold tw
    lib_ring
  rw [f, hh]
  lib_ring

variable {A X : Type} (I : (X → R) → R) (w : A → A → X → R)

/-- **neighbouring points, weights only** -/
def Nbr (x y : A) (d ε : R) : Prop :=
  ∃ (T1 T2 : X × X → X × X) (J1 J2 r : X × X → R) (η : R),
    (∀ z : X × X, O.le (K.mul (tw K) (K.mul (K.mul (w x x z.1) (w y y z.2)) (K.add K.one (r z))))
      (K.add (K.mul (J1 z) (K.mul (w x y (T1 z).1) (w y x (T1 z).2))) (K.mul (J2 z) (K.mul (w x y (T2 z).1) (w y x (T2 z).2))))) ∧
    (O.le (I2 I (fun z : X × X => K.mul (J1 z) (K.mul (w x y (T1 z).1) (w y x (T1 z).2)))) (K.add (I2 I (fun z : X × X => K.mul (w x y z.1) (w y x z.2))) η) ∧
      O.le (I2 I (fun z : X × X => K.mul (J2 z) (K.mul (w x y (T2 z).1) (w y x (T2 z).2)))) (K.add (I2 I (fun z : X × X => K.mul (w x y z.1) (w y x z.2))) η)) ∧
    O.le (K.mul (K.neg d) (I2 I (fun z : X × X => K.mul (w x x z.1) (w y y z.2)))) (I2 I (fun z : X × X => K.mul (K.mul (w x x z.1) (w y y z.2)) (r z))) ∧
    O.le η (K.mul ε (K.mul (I (w x x)) (I (w y y))))

theorem nbr (hI : Itg K O X I) (half : R) (h0 : O.le K.zero half) (hh : K.mul (tw K) half = K.one) (sy : ∀ x y, I (w y x) = I (w x y)) (x y : A) (d ε d' : R)
    (w0 : ∀ x y z, O.le K.zero (w x y z)) (hd : O.le (K.add d ε) d') (h : Nbr K O I w x y d ε) :
    O.le (K.mul (K.add K.one (K.neg d')) (K.mul (I (w x x)) (I (w y y)))) (K.mul (I (w x y)) (I (w x y))) := by
  obtain ⟨T1, T2, J1, J2, r, η, pt, a, mn, he⟩ := h
  have b := two K O (TwHops.it2 K O hI) half h0 hh (fun z : X × X => K.mul (w x x z.1) (w y y z.2)) (fun z : X × X => K.mul (w x y z.1) (w y x z.2)) r
    (fun z : X × X => K.mul (J1 z) (K.mul (w x y (T1 z).1) (w y x (T1 z).2))) (fun z : X × X => K.mul (J2 z) (K.mul (w x y (T2 z).1) (w y x (T2 z).2))) d η pt a.1 a.2 mn
  rw [TwRule.fac K O hI (w x x) (w y y), TwRule.fac K O hI (w x y) (w y x), sy x y] at b
  have z := O.mul_nonneg _ _ (TwRoad.inn K O hI (w x x) (w0 x x)) (TwRoad.inn K O hI (w y y) (w0 y y))
  clear pt a mn
  revert b z he
  generalize I (w x x) = s
  generalize I (w y y) = t
  generalize I (w x y) = v
  intro he b z
  have e := nn_add K O _ _ (nn_add K O _ _ (to_sub K O _ _ b) (to_sub K O _ _ he)) (O.mul_nonneg _ _ z (to_sub K O _ _ hd))
  refine of_cert K O _ _ _ e ?_
  lib_ring
end

/-- **distant configurations of the slice, rational numbers only** -/
theorem dist (M S : Nat) (F : MP) (hV : Sy S (iL M F)) (m : Nat) : ∃ D0, ∀ D (r : Un ratR → Q) (l : List (Un ratR)), D0 ≤ D → Exa r l D →
    (∀ u, ratO.le ratR.zero (r u)) → (∀ x y z, ratO.le ratR.zero (Wv M S F (m + m + 1) x y z)) → (∀ x : Pt S, YMChain.Pos ratR ratO (Kr S (kp S (iL M F) (m + m + 1)) x x)) →
    ∀ (half : Q), ratO.le ratR.zero half → ratR.mul (tw ratR) half = ratR.one → ∀ (d ε d' : Q), ratO.le ratR.zero d' → ratO.le d' ratR.one → ratO.le (ratR.add d ε) d' →
    ∀ (p : Nat → Pt S), (∀ j, Nbr ratR ratO (Fs ratR (wn r (Unroll.D M S (m + m + 1))) (ln l (Unroll.D M S (m + m + 1)))) (Wv M S F (m + m + 1)) (p j) (p (j + 1)) d ε) →
    ∀ (n : Nat) (δ : Q), YMChain.Pos ratR ratO δ → ratO.le δ ratR.one → ∀ s : Q,
    s = ratR.add (ratR.add ratR.one (ratR.neg δ)) (ratR.neg (ratR.mul (ratR.mul (cN ratR (n + 1)) (cN ratR (n + 1))) (ratR.add d' (ratR.add δ δ)))) → ratO.le ratR.zero s →
    ratO.le (ratR.mul (ratR.mul s s) (ratR.mul (Kr S (kp S (iL M F) (m + m + 1)) (p 0) (p 0)) (Kr S (kp S (iL M F) (m + m + 1)) (p (n + 1)) (p (n + 1)))))
      (ratR.mul (Kr S (kp S (iL M F) (m + m + 1)) (p 0) (p (n + 1))) (Kr S (kp S (iL M F) (m + m + 1)) (p 0) (p (n + 1)))) := by
  obtain ⟨D0, q⟩ := SliceFin.ker M S F (m + m + 1)
  refine ⟨D0, fun D r l hD hx r0 W0 kd half h0 hh d ε d' d0 d1 hd p hp n δ hδ hδ1 s hs s0 => ?_⟩
  have q' : ∀ x y, Kr S (kp S (iL M F) (m + m + 1)) x y = Fs ratR (wn r (Unroll.D M S (m + m + 1))) (ln l (Unroll.D M S (m + m + 1))) (Wv M S F (m + m + 1) x y) :=
    q D r l hD hx
  have hI := TwRule.fin ratR ratO _ (fun z => wn_nn r r0 (Unroll.D M S (m + m + 1)) z) (ln l (Unroll.D M S (m + m + 1)))
  have k0 : ∀ x y : Pt S, ratO.le ratR.zero (Kr S (kp S (iL M F) (m + m + 1)) x y) := fun x y => by
    rw [q' x y]
    exact TwRoad.inn ratR ratO hI _ (W0 x y)
  refine SliceAng.ang S (iL M F) hV m k0 kd p d' d0 d1 (fun j => ?_) n δ hδ hδ1 s hs s0
  rw [q', q', q']
  exact nbr ratR ratO _ _ hI half h0 hh (fun x y => by
    rw [← q' y x, ← q' x y]
    exact kp_sym S _ hV (m + m + 1) y.1 x.1 y.2.1 x.2.1 y.2.2 x.2.2) (p j) (p (j + 1)) d ε d' W0 hd (hp j)

end TwBare
#print axioms TwBare.two
#print axioms TwBare.nbr
#print axioms TwBare.dist
