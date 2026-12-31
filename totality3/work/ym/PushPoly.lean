/-
  ym/PushPoly — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 31a): the property Push of ym/CubeMono for the
  configurations of n links from one link at a time, asked only for the nonnegative functions which are polynomials of bounded degree in
  every link, with a weight χ_i, a kernel r_i and a constant C_i for every link i.
  On the finite lists of points of ym/LinkInv the property cannot be asked for every function: the third power of a point of the list is in
  general not a point of the list.
    P1       one link: Σ_ω β(ω) f(ω³) ≤ C Σ_ω β_r(ω) f(ω) for every polynomial f ≥ 0 of degree at most D
    chn, rn  the product of the weights and of the kernels
    push     **P1 for every link gives the same for n links, with the product of the constants**
  With f the autocorrelation of the diagonal this is the hypothesis of PolyInv.cube, J' being the product of the constants.
  P1 for one link is not proved here.  Its constant cannot be independent of D: near −1 the third power has unbounded density, so β_r must be
  bounded below there, for instance by mixing the uniform kernel into r.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.PolyLoss

namespace PushPoly

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing
open UVRec GaussSum CellLoss GroupMv PairCube CubeMono PolyInv SliceGp PushProd LinkInv PolyMap PolyLoss InvLoss

section
variable (w : Un ratR → Q) (l : List (Un ratR)) (D : Nat)

/-- **one link** -/
def P1 (χ : Un ratR → Q) (r : Un ratR → Un ratR → Q) (C : Q) : Prop :=
  ∀ f : Un ratR → Q, Pd D f → (∀ x, ratO.le ratR.zero (f x)) →
    ratO.le (I ratR w l (fun g => ratR.mul (au ratR (unG ratR) w l χ g) (f ((unG ratR).mu g ((unG ratR).mu g g))))) (ratR.mul C (I ratR w l (fun g => ratR.mul (sp ratR (unG ratR) w l χ r g) (f g))))

variable (χ : Nat → Un ratR → Q) (r : Nat → Un ratR → Un ratR → Q) (C : Nat → Q)

/-- the weight, the kernel and the constant of the links i, i + 1, … -/
def chn : (n i : Nat) → Cf ratR n → Q
  | 0, _ => fun _ => ratR.one
  | n + 1, i => cc ratR (χ i) (chn n (i + 1))
def rn : (n i : Nat) → Cf ratR n → Cf ratR n → Q
  | 0, _ => fun _ _ => ratR.one
  | n + 1, i => rr ratR (r i) (rn n (i + 1))
def Cn : (n i : Nat) → Q
  | 0, _ => ratR.one
  | n + 1, i => ratR.mul (C i) (Cn n (i + 1))

variable (w0 : ∀ u, ratO.le ratR.zero (w u)) (χ0 : ∀ i x, ratO.le ratR.zero (χ i x)) (r0 : ∀ i x y, ratO.le ratR.zero (r i x y)) (C0 : ∀ i, ratO.le ratR.zero (C i))

include χ0 in
theorem chn_nn : ∀ (n i : Nat) (x : Cf ratR n), ratO.le ratR.zero (chn χ n i x)
  | 0, _, _ => IntBox.one_nn'
  | n + 1, i, x => ratO.mul_nonneg _ _ (χ0 i x.1) (chn_nn n (i + 1) x.2)
include r0 in
theorem rn_nn : ∀ (n i : Nat) (x y : Cf ratR n), ratO.le ratR.zero (rn r n i x y)
  | 0, _, _, _ => IntBox.one_nn'
  | n + 1, i, x, y => ratO.mul_nonneg _ _ (r0 i x.1 y.1) (rn_nn n (i + 1) x.2 y.2)
include C0 in
theorem Cn_nn : ∀ n i : Nat, ratO.le ratR.zero (Cn C n i)
  | 0, _ => IntBox.one_nn'
  | n + 1, i => ratO.mul_nonneg _ _ (C0 i) (Cn_nn n (i + 1))

include w0 χ0 r0 C0 in
/-- **n links** -/
theorem push (h : ∀ i, P1 w l D (χ i) (r i) (C i)) : ∀ (n i : Nat) (f : Cf ratR n → Q), PN D n f → (∀ x, ratO.le ratR.zero (f x)) →
    ratO.le (I ratR (wn w n) (ln l n) (fun g => ratR.mul (au ratR (cfG ratR n) (wn w n) (ln l n) (chn χ n i) g) (f ((cfG ratR n).mu g ((cfG ratR n).mu g g)))))
      (ratR.mul (Cn C n i) (I ratR (wn w n) (ln l n) (fun g => ratR.mul (sp ratR (cfG ratR n) (wn w n) (ln l n) (chn χ n i) (rn r n i) g) (f g))))
  | 0, i, f, _, _ => by
    refine TripleE.le_of_eq' ratR ratO _ _ ?_
    show ratR.add (ratR.mul ratR.one (ratR.mul (ratR.add (ratR.mul ratR.one (ratR.mul ratR.one ratR.one)) ratR.zero) (f ()))) ratR.zero =
      ratR.mul ratR.one (ratR.add (ratR.mul ratR.one (ratR.mul (ratR.add (ratR.mul ratR.one (ratR.add (ratR.mul ratR.one (ratR.mul ratR.one (ratR.mul ratR.one ratR.one))) ratR.zero)) ratR.zero) (f ()))) ratR.zero)
    generalize f () = x
    lib_ring
  | n + 1, i, f, hf, f0 => by
    let W := wn w n
    let L := ln l n
    let H := cfG ratR n
    let X := chn χ n (i + 1)
    let Y := rn r n (i + 1)
    have W0 : ∀ x, ratO.le ratR.zero (W x) := wn_nn w w0 n
    have X0 := chn_nn χ χ0 n (i + 1)
    have Y0 := rn_nn r r0 n (i + 1)
    have sp0 : ∀ g, ratO.le ratR.zero (sp ratR H W L X Y g) := fun g => I_nn ratR ratO W L W0 _ (fun x => I_nn ratR ratO W L W0 _ (fun x' => ratO.mul_nonneg _ _ (Y0 _ _) (ratO.mul_nonneg _ _ (X0 _) (X0 _))))
    have au0 : ∀ g, ratO.le ratR.zero (au ratR (unG ratR) w l (χ i) g) := fun g => I_nn ratR ratO w l w0 _ (fun x => ratO.mul_nonneg _ _ (χ0 i _) (χ0 i _))
    -- the later links, for a fixed ratio of the first
    have s1 : ratO.le (I ratR w l (fun x => I ratR W L (fun y => ratR.mul (ratR.mul (au ratR (unG ratR) w l (χ i) x) (au ratR H W L X y)) (f ((unG ratR).mu x ((unG ratR).mu x x), H.mu y (H.mu y y))))))
        (I ratR w l (fun x => ratR.mul (Cn C n (i + 1)) (ratR.mul (au ratR (unG ratR) w l (χ i) x) (I ratR W L (fun y => ratR.mul (sp ratR H W L X Y y) (f ((unG ratR).mu x ((unG ratR).mu x x), y))))))) := I_mo ratR ratO w l w0 _ _ (fun x => by
      have q := push h n (i + 1) (fun y => f ((unG ratR).mu x ((unG ratR).mu x x), y)) (hf.2 _) (fun y => f0 _)
      have e : I ratR W L (fun y => ratR.mul (ratR.mul (au ratR (unG ratR) w l (χ i) x) (au ratR H W L X y)) (f ((unG ratR).mu x ((unG ratR).mu x x), H.mu y (H.mu y y)))) =
          ratR.mul (au ratR (unG ratR) w l (χ i) x) (I ratR W L (fun y => ratR.mul (au ratR H W L X y) (f ((unG ratR).mu x ((unG ratR).mu x x), H.mu y (H.mu y y))))) := by
        rw [← I_c]
        exact I_cg ratR W L _ _ (fun y => by
          generalize au ratR H W L X y = p
          lib_ring)
      rw [e]
      exact of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (au0 x) (to_sub ratR ratO _ _ q)) (by
        show ratR.add (ratR.mul (Cn C n (i + 1)) (ratR.mul (au ratR (unG ratR) w l (χ i) x) (I ratR W L (fun y => ratR.mul (sp ratR H W L X Y y) (f ((unG ratR).mu x ((unG ratR).mu x x), y))))))
          (ratR.neg (ratR.mul (au ratR (unG ratR) w l (χ i) x) (I ratR W L (fun y => ratR.mul (au ratR H W L X y) (f ((unG ratR).mu x ((unG ratR).mu x x), H.mu y (H.mu y y))))))) =
          ratR.mul (au ratR (unG ratR) w l (χ i) x) (ratR.add (ratR.mul (Cn C n (i + 1)) (I ratR W L (fun y => ratR.mul (sp ratR H W L X Y y) (f ((unG ratR).mu x ((unG ratR).mu x x), y)))))
            (ratR.neg (I ratR W L (fun y => ratR.mul (au ratR H W L X y) (f ((unG ratR).mu x ((unG ratR).mu x x), H.mu y (H.mu y y)))))))
        generalize I ratR W L (fun y => ratR.mul (sp ratR H W L X Y y) (f ((unG ratR).mu x ((unG ratR).mu x x), y))) = u
        generalize I ratR W L (fun y => ratR.mul (au ratR H W L X y) (f ((unG ratR).mu x ((unG ratR).mu x x), H.mu y (H.mu y y)))) = v
        lib_ring))
    -- the first link
    have s2 := h i (fun x => I ratR W L (fun y => ratR.mul (sp ratR H W L X Y y) (f (x, y))))
      (pd_sm D W (fun x y => ratR.mul (sp ratR H W L X Y y) (f (x, y))) (fun y => pd_sc D _ _ (hf.1 y)) L)
      (fun x => I_nn ratR ratO W L W0 _ (fun y => ratO.mul_nonneg _ _ (sp0 y) (f0 _)))
    rw [I_c] at s1
    have eL : I ratR (wn w (n + 1)) (ln l (n + 1)) (fun g => ratR.mul (au ratR (cfG ratR (n + 1)) (wn w (n + 1)) (ln l (n + 1)) (chn χ (n + 1) i) g) (f ((cfG ratR (n + 1)).mu g ((cfG ratR (n + 1)).mu g g)))) =
        I ratR w l (fun x => I ratR W L (fun y => ratR.mul (ratR.mul (au ratR (unG ratR) w l (χ i) x) (au ratR H W L X y)) (f ((unG ratR).mu x ((unG ratR).mu x x), H.mu y (H.mu y y))))) := by
      refine (I_pr ratR w l W L _).trans ?_
      exact I_cg ratR w l _ _ (fun x => I_cg ratR W L _ _ (fun y => congrArg (fun t => ratR.mul t (f ((unG ratR).mu x ((unG ratR).mu x x), H.mu y (H.mu y y)))) (au_pr ratR (unG ratR) H w l (χ i) W L X (x, y))))
    have eM : I ratR (wn w (n + 1)) (ln l (n + 1)) (fun g => ratR.mul (sp ratR (cfG ratR (n + 1)) (wn w (n + 1)) (ln l (n + 1)) (chn χ (n + 1) i) (rn r (n + 1) i) g) (f g)) =
        I ratR w l (fun x => ratR.mul (sp ratR (unG ratR) w l (χ i) (r i) x) (I ratR W L (fun y => ratR.mul (sp ratR H W L X Y y) (f (x, y))))) := by
      refine (I_pr ratR w l W L _).trans ?_
      refine I_cg ratR w l _ _ (fun x => ?_)
      rw [← I_c]
      refine I_cg ratR W L _ _ (fun y => ?_)
      refine (congrArg (fun t => ratR.mul t (f (x, y))) (sp_pr ratR (unG ratR) H w l (χ i) (r i) W L X Y (x, y))).trans ?_
      show ratR.mul (ratR.mul (sp ratR (unG ratR) w l (χ i) (r i) x) (sp ratR H W L X Y y)) (f (x, y)) = ratR.mul (sp ratR (unG ratR) w l (χ i) (r i) x) (ratR.mul (sp ratR H W L X Y y) (f (x, y)))
      generalize sp ratR H W L X Y y = p
      lib_ring
    rw [eL, eM]
    refine ratO.le_trans _ _ _ s1 (of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (Cn_nn C C0 n (i + 1)) (to_sub ratR ratO _ _ s2)) ?_)
    show ratR.add (ratR.mul (ratR.mul (C i) (Cn C n (i + 1))) _) _ = _
    generalize I ratR w l (fun x => ratR.mul (sp ratR (unG ratR) w l (χ i) (r i) x) (I ratR W L (fun y => ratR.mul (sp ratR H W L X Y y) (f (x, y))))) = u
    generalize I ratR w l (fun x => ratR.mul (au ratR (unG ratR) w l (χ i) x) (I ratR W L (fun y => ratR.mul (sp ratR H W L X Y y) (f ((unG ratR).mu x ((unG ratR).mu x x), y))))) = v
    lib_ring

end

end PushPoly

#print axioms PushPoly.chn_nn
#print axioms PushPoly.rn_nn
#print axioms PushPoly.Cn_nn
#print axioms PushPoly.push
