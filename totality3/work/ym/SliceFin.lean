/-
  ym/SliceFin — T45, CL1-b3 (Band0, step 47m-9b2, route d, part 100): the kernel of a time slice as a finite sum over all inner links, and the overlap at distant
  configurations with the comparison of neighbours as the one analytic hypothesis.
  V = ∫ F over M time links is the kernel of one step, Rq the product of the steps with all inner links (ym/Unroll).
    ker      **k(x,y) = Σ_z w(z) Rq(z, x, y) for the kernel of n + 1 steps**, for every rule which is exact to a large degree
    img      the image of such a sum in the ring of the exponential is the sum of the images
    dist     **if Rq ≥ 0 and the neighbours on a path satisfy ym/TwRule.Nbr for the weights h(Rq(z,x,y)) and this sum, then for every δ > 0 with
             s = 1 − δ − (n+1)² (d' + 2δ) ≥ 0: k(x_0,x_{n+1})² ≥ s² k(x_0,x_0) k(x_{n+1},x_{n+1})**
  The formula which was a hypothesis in ym/SliceNbr is proved here.  OPEN is Nbr with constants for which (n+1)² d' is bounded below 1 for all boxes; it is a
  HYPOTHESIS, as are the positivity of the weights and of the diagonal and the map h of the rationals.  Lean 4 core only, no axioms.
-/
import ym.SliceNbr
import ym.KerSum
import ym.Unroll

namespace SliceFin

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP HaarGenI SliceKer SliceTri
open SU2Char (cN)
open GaussLoss (tw)
open GaussSum (sm)
open SlabInt (iL)
open HaarSum (enc enc_uc)
open SliceGp (Un)
open LinkInv (wn ln wn_nn)
open ChiExp (Exa)
open TwRule (Fs)
open SliceNbr (Hm)

/-- the value of the product of the steps -/
def Wv (M S : Nat) (F : MP) (n : Nat) (x y : Pt S) (z : SliceGp.Cf ratR (Unroll.D M S n)) : Q :=
  evC SU2.N (Unroll.Rq M S (fun _ => F) n) (enc (Unroll.D M S n) z ++ cat [x.1, y.1])

/-- **the kernel of n + 1 steps is a finite sum over all inner links** -/
theorem ker (M S : Nat) (F : MP) (n : Nat) : ∃ D0, ∀ D (w : Un ratR → Q) (l : List (Un ratR)), D0 ≤ D → Exa w l D → ∀ x y : Pt S,
    Kr S (kp S (iL M F) n) x y = sm ratR (fun z => ratR.mul (wn w (Unroll.D M S n) z) (Wv M S F n x y z)) (ln l (Unroll.D M S n)) := by
  obtain ⟨D0, h⟩ := KerSum.dg_ex (Unroll.Rq M S (fun _ => F) n)
  refine ⟨D0, fun D w l hD hx x y => ?_⟩
  unfold Kr
  rw [← Unroll.kq_kp M S F n, Unroll.unroll M S (fun _ => F) n x.1 y.1 x.2.1 y.2.1 x.2.2 y.2.2]
  exact KerSum.iL_sum w l D hx (cat [x.1, y.1]) (Unroll.D M S n) _ (PolyMap.dg_le D0 D hD _ h)

section
variable {R : Type} (K : DetChain.CRing R) (O : YMChain.ORing K) (h : Q → R) (H : Hm K O h)

include H in
theorem h_zero : h ratR.zero = K.zero := by
  have a := H.ad ratR.one (ratR.neg ratR.one)
  rw [H.ng, H.on, show ratR.add ratR.one (ratR.neg ratR.one) = ratR.zero by lib_ring] at a
  rw [a]
  lib_ring

include H in
theorem img {X : Type} (w f : X → Q) : ∀ l : List X, h (sm ratR (fun z => ratR.mul (w z) (f z)) l) = Fs K (fun z => h (w z)) l (fun z => h (f z))
  | [] => h_zero K O h H
  | a :: l => by
    show h (ratR.add (ratR.mul (w a) (f a)) (sm ratR (fun z => ratR.mul (w z) (f z)) l)) = K.add (K.mul (h (w a)) (h (f a))) (Fs K (fun z => h (w z)) l (fun z => h (f z)))
    rw [H.ad, H.ml, img w f l]

variable (E : R → R) (Ea : ∀ a b, E (K.add a b) = K.mul (E a) (E b)) (E0 : E K.zero = K.one) (E1 : ∀ a, O.le (K.add K.one a) (E a)) (En : ∀ a, O.le K.zero (E a))
  (E2 : ∀ a, O.le (K.add (tw K) (K.mul a a)) (K.add (E a) (E (K.neg a))))

include H Ea E0 E1 En E2 in
/-- **distant configurations, from the comparison of neighbours** -/
theorem dist (mo : ∀ a b, ratO.le a b → O.le (h a) (h b)) (M S : Nat) (F : MP) (hV : Sy S (iL M F)) (m : Nat) : ∃ D0, ∀ D (r : Un ratR → Q) (l : List (Un ratR)), D0 ≤ D → Exa r l D →
    (∀ u, ratO.le ratR.zero (r u)) → (∀ x y z, ratO.le ratR.zero (Wv M S F (m + m + 1) x y z)) → (∀ x : Pt S, YMChain.Pos ratR ratO (Kr S (kp S (iL M F) (m + m + 1)) x x)) →
    ∀ (half : R), O.le K.zero K.one → O.le K.zero half → K.mul (tw K) half = K.one →
    ∀ (c d ε g : R), O.le K.zero c → O.le K.zero g → K.mul g (K.mul c c) = K.one → ∀ (d' : Q), ratO.le ratR.zero d' → ratO.le d' ratR.one →
    O.le (K.add K.one (K.neg (h d'))) (K.mul g (K.add (K.add K.one (K.neg d)) (K.neg ε))) →
    ∀ (p : Nat → Pt S), (∀ j, TwRule.Nbr K O E (Fs K (fun z => h (wn r (Unroll.D M S (m + m + 1)) z)) (ln l (Unroll.D M S (m + m + 1)))) half
      (fun x y z => h (Wv M S F (m + m + 1) x y z)) (p j) (p (j + 1)) c d ε) →
    ∀ (n : Nat) (δ : Q), YMChain.Pos ratR ratO δ → ratO.le δ ratR.one → ∀ s : Q,
    s = ratR.add (ratR.add ratR.one (ratR.neg δ)) (ratR.neg (ratR.mul (ratR.mul (cN ratR (n + 1)) (cN ratR (n + 1))) (ratR.add d' (ratR.add δ δ)))) → ratO.le ratR.zero s →
    ratO.le (ratR.mul (ratR.mul s s) (ratR.mul (Kr S (kp S (iL M F) (m + m + 1)) (p 0) (p 0)) (Kr S (kp S (iL M F) (m + m + 1)) (p (n + 1)) (p (n + 1)))))
      (ratR.mul (Kr S (kp S (iL M F) (m + m + 1)) (p 0) (p (n + 1))) (Kr S (kp S (iL M F) (m + m + 1)) (p 0) (p (n + 1)))) := by
  obtain ⟨D0, q⟩ := ker M S F (m + m + 1)
  refine ⟨D0, fun D r l hD hx r0 W0 kd half h1 h0 hh c d ε g c0 g0 hg d' d0 d1 hd p hp n δ hδ hδ1 s hs s0 => ?_⟩
  have q' := q D r l hD hx
  have hk : ∀ x y, h (Kr S (kp S (iL M F) (m + m + 1)) x y) = Fs K (fun z => h (wn r (Unroll.D M S (m + m + 1)) z)) (ln l (Unroll.D M S (m + m + 1)))
      (fun z => h (Wv M S F (m + m + 1) x y z)) := fun x y => by
    rw [q' x y]
    exact img K O h H _ _ _
  have hz := h_zero K O h H
  have n0 : ∀ a, ratO.le ratR.zero a → O.le K.zero (h a) := fun a ha => by
    have b := mo _ _ ha
    rw [hz] at b
    exact b
  have k0 : ∀ x y : Pt S, ratO.le ratR.zero (Kr S (kp S (iL M F) (m + m + 1)) x y) := fun x y => by
    rw [q' x y]
    exact CellLoss_nn _ _ (fun z => ratO.mul_nonneg _ _ (wn_nn r r0 _ z) (W0 x y z))
  exact SliceNbr.slice K O E Ea E0 E1 En E2 h H S (iL M F) hV m k0 kd (TwRule.fin K O _ (fun z => n0 _ (wn_nn r r0 _ z)) _) h1 half h0 hh
    (fun x y z => h (Wv M S F (m + m + 1) x y z)) (fun x y z => n0 _ (W0 x y z))
    (fun x y => by
      rw [← hk y x, ← hk x y]
      exact congrArg h (kp_sym S _ hV (m + m + 1) y.1 x.1 y.2.1 x.2.1 y.2.2 x.2.2))
    hk c d ε g c0 g0 hg d' d0 d1 hd p hp n δ hδ hδ1 s hs s0
where
  /-- a sum of numbers ≥ 0 -/
  CellLoss_nn {X : Type} (f : X → Q) : ∀ l : List X, (∀ z, ratO.le ratR.zero (f z)) → ratO.le ratR.zero (sm ratR f l)
    | [], _ => ratO.le_refl _
    | a :: l, k => UVRec.nn_add ratR ratO _ _ (k a) (CellLoss_nn f l k)
end

end SliceFin
#print axioms SliceFin.ker
#print axioms SliceFin.h_zero
#print axioms SliceFin.img
#print axioms SliceFin.dist
