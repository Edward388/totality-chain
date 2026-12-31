/-
  ym/WedFin — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2): the excess of the loss is squared when the time is
  doubled, for every symmetric kernel on a finite weighted set (ym/WedgeLoss has this for the polynomial kernels of a box).
    cs       the inequality of Cauchy and Schwarz for a weighted sum, with signs
    hs_cp    the sum of the squares of a composition: hs (M ∘ N) ≤ hs M · hs N
    cp_wd    the kernel M(x,y) M(x',y') − M(x,y') M(x',y) on pairs composes to 2 times the one of M ∘ M;  hs_wd  its sum of squares
    gap      **8 (Z2² − Z4) ≤ (2 z² − 2 Z2)²**, z = hs M, Z2 = hs (M ∘ M), Z4 = hs of the fourth power
    los_dbl  **if the loss of n steps, n even, is at most 1 + ε with ε ≤ 1, the loss of 2 n steps is at most 1 + ε²**
    los_it   after j doublings the loss is at most 1 + ε^(2^j)
  So a mode whose loss is at most 2 at its own time has an excess at the time of the box which is small like a power of a power, and with
  ym/ModeProd the excesses of the modes can be summed.  No trace of a Gaussian kernel is computed.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.ModeProd
import ym.TimeDecay

namespace WedFin

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open YMChain (Pos)
open GaussSum CellLoss CubeMono PushProd ModeProd
open TimeDecay (pw pw_nn pw_one)

section
variable {A : Type} (w : A → Q) (l : List A)

theorem lin (a b c d : Q) (f g h k : A → Q) : I ratR w l (fun x => ratR.add (ratR.add (ratR.mul a (f x)) (ratR.mul b (g x))) (ratR.add (ratR.mul c (h x)) (ratR.mul d (k x)))) =
    ratR.add (ratR.add (ratR.mul a (I ratR w l f)) (ratR.mul b (I ratR w l g))) (ratR.add (ratR.mul c (I ratR w l h)) (ratR.mul d (I ratR w l k))) := by
  rw [I_ad ratR w l (fun x => ratR.add (ratR.mul a (f x)) (ratR.mul b (g x))) (fun x => ratR.add (ratR.mul c (h x)) (ratR.mul d (k x))),
    I_ad ratR w l (fun x => ratR.mul a (f x)) (fun x => ratR.mul b (g x)), I_ad ratR w l (fun x => ratR.mul c (h x)) (fun x => ratR.mul d (k x)),
    I_c, I_c, I_c, I_c]

/-- the composition and the sum of the squares -/
def cp (M N : A → A → Q) (x y : A) : Q := I ratR w l (fun z => ratR.mul (M x z) (N z y))
def hs (M : A → A → Q) : Q := I ratR w l (fun p => I ratR w l (fun q => ratR.mul (M p q) (M p q)))

variable (w0 : ∀ z, ratO.le ratR.zero (w z))

include w0 in
theorem hs_nn (M : A → A → Q) : ratO.le ratR.zero (hs w l M) := I_nn ratR ratO w l w0 _ (fun _ => I_nn ratR ratO w l w0 _ (fun _ => SphPos.sq0 _))

/-- the number −1 -/
def m1 : Q := ratR.neg ratR.one
theorem two_eq (x : Q) : ratR.mul (ratR.add ratR.one ratR.one) x = ratR.add x x := by lib_ring

include w0 in
/-- **the inequality of Cauchy and Schwarz** -/
theorem cs (f g : A → Q) : ratO.le (ratR.mul (I ratR w l (fun x => ratR.mul (f x) (g x))) (I ratR w l (fun x => ratR.mul (f x) (g x))))
    (ratR.mul (I ratR w l (fun x => ratR.mul (f x) (f x))) (I ratR w l (fun x => ratR.mul (g x) (g x)))) := by
  have h : ratO.le ratR.zero (I ratR w l (fun x => I ratR w l (fun y => ratR.mul (ratR.add (ratR.mul (f x) (g y)) (ratR.neg (ratR.mul (f y) (g x)))) (ratR.add (ratR.mul (f x) (g y)) (ratR.neg (ratR.mul (f y) (g x))))))) :=
    I_nn ratR ratO w l w0 _ (fun _ => I_nn ratR ratO w l w0 _ (fun _ => SphPos.sq0 _))
  have e : (I ratR w l (fun x => I ratR w l (fun y => ratR.mul (ratR.add (ratR.mul (f x) (g y)) (ratR.neg (ratR.mul (f y) (g x)))) (ratR.add (ratR.mul (f x) (g y)) (ratR.neg (ratR.mul (f y) (g x))))))) =
      ratR.mul (ratR.add ratR.one ratR.one) (ratR.add (ratR.mul (I ratR w l (fun x => ratR.mul (f x) (f x))) (I ratR w l (fun x => ratR.mul (g x) (g x))))
        (ratR.neg (ratR.mul (I ratR w l (fun x => ratR.mul (f x) (g x))) (I ratR w l (fun x => ratR.mul (f x) (g x)))))) := by
    generalize eF : I ratR w l (fun x => ratR.mul (f x) (f x)) = F
    generalize eG : I ratR w l (fun x => ratR.mul (g x) (g x)) = G
    generalize eP : I ratR w l (fun x => ratR.mul (f x) (g x)) = P
    have i1 : ∀ x, I ratR w l (fun y => ratR.mul (ratR.add (ratR.mul (f x) (g y)) (ratR.neg (ratR.mul (f y) (g x)))) (ratR.add (ratR.mul (f x) (g y)) (ratR.neg (ratR.mul (f y) (g x))))) =
        ratR.add (ratR.add (ratR.mul G (ratR.mul (f x) (f x))) (ratR.mul F (ratR.mul (g x) (g x)))) (ratR.add (ratR.mul (ratR.neg P) (ratR.mul (f x) (g x))) (ratR.mul (ratR.neg P) (ratR.mul (f x) (g x)))) := fun x => by
      refine (I_cg ratR w l _ (fun y => ratR.add (ratR.add (ratR.mul (ratR.mul (f x) (f x)) (ratR.mul (g y) (g y))) (ratR.mul (ratR.mul (g x) (g x)) (ratR.mul (f y) (f y))))
        (ratR.add (ratR.mul (ratR.neg (ratR.mul (f x) (g x))) (ratR.mul (f y) (g y))) (ratR.mul (ratR.neg (ratR.mul (f x) (g x))) (ratR.mul (f y) (g y))))) (fun y => ?_)).trans ?_
      · generalize f x = a
        generalize g x = b
        generalize f y = c
        generalize g y = d
        lib_ring
      · rw [lin, eF, eG, eP]
        generalize f x = a
        generalize g x = b
        lib_ring
    rw [I_cg ratR w l _ _ i1, lin, eF, eG, eP]
    lib_ring
  rw [e] at h
  have k : ratO.le (ratR.mul (ratR.add ratR.one ratR.one) ratR.zero) (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add (ratR.mul (I ratR w l (fun x => ratR.mul (f x) (f x))) (I ratR w l (fun x => ratR.mul (g x) (g x))))
        (ratR.neg (ratR.mul (I ratR w l (fun x => ratR.mul (f x) (g x))) (I ratR w l (fun x => ratR.mul (f x) (g x))))))) :=
    ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (by lib_ring)) h
  exact UVRec.of_sub ratR ratO _ _ (LossOrd.can _ _ _ LimLe.two_pos k)

theorem dbl (f g : A → Q) : I ratR w l (fun x => I ratR w l (fun y => ratR.mul (f x) (g y))) = ratR.mul (I ratR w l f) (I ratR w l g) := by
  refine (I_cg ratR w l _ (fun x => ratR.mul (I ratR w l g) (f x)) (fun x => (I_c ratR w l (f x) g).trans (ratR.mul_comm _ _))).trans ?_
  exact (I_c ratR w l (I ratR w l g) f).trans (ratR.mul_comm _ _)

include w0 in
/-- **the squares of a composition** -/
theorem hs_cp (M N : A → A → Q) : ratO.le (hs w l (cp w l M N)) (ratR.mul (hs w l M) (hs w l N)) := by
  refine ratO.le_trans _ _ _ (I_mo ratR ratO w l w0 _ _ (fun x => I_mo ratR ratO w l w0 _ _ (fun y => cs w l w0 (fun z => M x z) (fun z => N z y)))) (R2aAbs.leq ratR ratO _ _ ?_)
  rw [dbl w l (fun x => I ratR w l (fun z => ratR.mul (M x z) (M x z))) (fun y => I ratR w l (fun z => ratR.mul (N z y) (N z y)))]
  exact congrArg (ratR.mul (hs w l M)) (I_sw ratR w l (fun y z => ratR.mul (N z y) (N z y)))

/-! ## pairs -/

/-- the kernel on pairs -/
def wd (M : A → A → Q) (p q : A × A) : Q := ratR.add (ratR.mul (M p.1 q.1) (M p.2 q.2)) (ratR.neg (ratR.mul (M p.1 q.2) (M p.2 q.1)))

theorem cp_wd (M : A → A → Q) (p q : A × A) : cp (ww ratR w w) (px l l) (wd M) (wd M) p q = ratR.mul (ratR.add ratR.one ratR.one) (wd (cp w l M M) p q) := by
  obtain ⟨x, x'⟩ := p
  obtain ⟨y, y'⟩ := q
  refine (I_cg ratR _ _ _ (fun z : A × A => ratR.add (ratR.add (ratR.mul ratR.one (ratR.mul (ratR.mul (M x z.1) (M z.1 y)) (ratR.mul (M x' z.2) (M z.2 y')))) (ratR.mul m1 (ratR.mul (ratR.mul (M x z.1) (M z.1 y')) (ratR.mul (M x' z.2) (M z.2 y)))))
    (ratR.add (ratR.mul m1 (ratR.mul (ratR.mul (M x' z.1) (M z.1 y)) (ratR.mul (M x z.2) (M z.2 y')))) (ratR.mul ratR.one (ratR.mul (ratR.mul (M x' z.1) (M z.1 y')) (ratR.mul (M x z.2) (M z.2 y)))))) (fun z => ?_)).trans ?_
  · show ratR.mul (ratR.add (ratR.mul (M x z.1) (M x' z.2)) (ratR.neg (ratR.mul (M x z.2) (M x' z.1)))) (ratR.add (ratR.mul (M z.1 y) (M z.2 y')) (ratR.neg (ratR.mul (M z.1 y') (M z.2 y)))) = _
    unfold m1
    generalize M x z.1 = a1
    generalize M x' z.2 = a2
    generalize M x z.2 = a3
    generalize M x' z.1 = a4
    generalize M z.1 y = a5
    generalize M z.2 y' = a6
    generalize M z.1 y' = a7
    generalize M z.2 y = a8
    lib_ring
  · rw [lin, I_mu w l w l (fun z => ratR.mul (M x z) (M z y)) (fun z => ratR.mul (M x' z) (M z y')), I_mu w l w l (fun z => ratR.mul (M x z) (M z y')) (fun z => ratR.mul (M x' z) (M z y)),
      I_mu w l w l (fun z => ratR.mul (M x' z) (M z y)) (fun z => ratR.mul (M x z) (M z y')), I_mu w l w l (fun z => ratR.mul (M x' z) (M z y')) (fun z => ratR.mul (M x z) (M z y))]
    show ratR.add (ratR.add (ratR.mul ratR.one (ratR.mul (cp w l M M x y) (cp w l M M x' y'))) (ratR.mul m1 (ratR.mul (cp w l M M x y') (cp w l M M x' y))))
      (ratR.add (ratR.mul m1 (ratR.mul (cp w l M M x' y) (cp w l M M x y'))) (ratR.mul ratR.one (ratR.mul (cp w l M M x' y') (cp w l M M x y)))) =
      ratR.mul (ratR.add ratR.one ratR.one) (ratR.add (ratR.mul (cp w l M M x y) (cp w l M M x' y')) (ratR.neg (ratR.mul (cp w l M M x y') (cp w l M M x' y))))
    unfold m1
    generalize cp w l M M x y = a1
    generalize cp w l M M x' y' = a2
    generalize cp w l M M x y' = a3
    generalize cp w l M M x' y = a4
    lib_ring

/-- the sum of the squares of a row -/
def ro (M : A → A → Q) (x : A) : Q := I ratR w l (fun y => ratR.mul (M x y) (M x y))

/-- **the squares of the kernel on pairs** -/
theorem hs_wd (M : A → A → Q) (sM : ∀ x y, M x y = M y x) :
    hs (ww ratR w w) (px l l) (wd M) = ratR.mul (ratR.add ratR.one ratR.one) (ratR.add (ratR.mul (hs w l M) (hs w l M)) (ratR.neg (hs w l (cp w l M M)))) := by
  have r : ∀ p : A × A, I ratR (ww ratR w w) (px l l) (fun q => ratR.mul (wd M p q) (wd M p q)) =
      ratR.add (ratR.add (ratR.mul ratR.one (ratR.mul (ro w l M p.1) (ro w l M p.2))) (ratR.mul ratR.one (ratR.mul (ro w l M p.1) (ro w l M p.2))))
        (ratR.add (ratR.mul m1 (ratR.mul (cp w l M M p.1 p.2) (cp w l M M p.1 p.2))) (ratR.mul m1 (ratR.mul (cp w l M M p.1 p.2) (cp w l M M p.1 p.2)))) := fun p => by
    obtain ⟨x, x'⟩ := p
    have a : ∀ u v : A, I ratR w l (fun y => ratR.mul (M u y) (M v y)) = cp w l M M u v := fun u v => I_cg ratR w l _ _ (fun y => congrArg (ratR.mul (M u y)) (sM v y))
    refine (I_cg ratR _ _ _ (fun q : A × A => ratR.add (ratR.add (ratR.mul ratR.one (ratR.mul (ratR.mul (M x q.1) (M x q.1)) (ratR.mul (M x' q.2) (M x' q.2)))) (ratR.mul ratR.one (ratR.mul (ratR.mul (M x' q.1) (M x' q.1)) (ratR.mul (M x q.2) (M x q.2)))))
      (ratR.add (ratR.mul m1 (ratR.mul (ratR.mul (M x q.1) (M x' q.1)) (ratR.mul (M x q.2) (M x' q.2)))) (ratR.mul m1 (ratR.mul (ratR.mul (M x q.1) (M x' q.1)) (ratR.mul (M x q.2) (M x' q.2)))))) (fun q => ?_)).trans ?_
    · show ratR.mul (ratR.add (ratR.mul (M x q.1) (M x' q.2)) (ratR.neg (ratR.mul (M x q.2) (M x' q.1)))) (ratR.add (ratR.mul (M x q.1) (M x' q.2)) (ratR.neg (ratR.mul (M x q.2) (M x' q.1)))) = _
      unfold m1
      generalize M x q.1 = a1
      generalize M x' q.2 = a2
      generalize M x q.2 = a3
      generalize M x' q.1 = a4
      lib_ring
    · rw [lin, I_mu w l w l (fun z => ratR.mul (M x z) (M x z)) (fun z => ratR.mul (M x' z) (M x' z)), I_mu w l w l (fun z => ratR.mul (M x' z) (M x' z)) (fun z => ratR.mul (M x z) (M x z)),
        I_mu w l w l (fun z => ratR.mul (M x z) (M x' z)) (fun z => ratR.mul (M x z) (M x' z)), a x x']
      show ratR.add (ratR.add (ratR.mul ratR.one (ratR.mul (ro w l M x) (ro w l M x'))) (ratR.mul ratR.one (ratR.mul (ro w l M x') (ro w l M x)))) _ = _
      rw [ratR.mul_comm (ro w l M x') (ro w l M x)]
  show I ratR (ww ratR w w) (px l l) (fun p => I ratR (ww ratR w w) (px l l) (fun q => ratR.mul (wd M p q) (wd M p q))) = _
  rw [I_cg ratR _ _ _ _ r, lin, I_mu w l w l (ro w l M) (ro w l M), I_pr ratR w l w l (fun p : A × A => ratR.mul (cp w l M M p.1 p.2) (cp w l M M p.1 p.2))]
  show ratR.add (ratR.add (ratR.mul ratR.one (ratR.mul (hs w l M) (hs w l M))) (ratR.mul ratR.one (ratR.mul (hs w l M) (hs w l M)))) (ratR.add (ratR.mul m1 (hs w l (cp w l M M))) (ratR.mul m1 (hs w l (cp w l M M)))) = _
  unfold m1
  generalize hs w l M = a
  generalize hs w l (cp w l M M) = b
  lib_ring

theorem cp_sy (M : A → A → Q) (sM : ∀ x y, M x y = M y x) (x y : A) : cp w l M M x y = cp w l M M y x :=
  I_cg ratR w l _ _ (fun z => by rw [sM x z, sM z y, ratR.mul_comm])

theorem hs_2 (M N : A → A → Q) (h : ∀ p q, M p q = ratR.mul (ratR.add ratR.one ratR.one) (N p q)) : hs w l M = ratR.mul LossOrd.four (hs w l N) := by
  unfold hs
  rw [← I_c]
  refine I_cg ratR w l _ _ (fun p => ?_)
  rw [← I_c]
  refine I_cg ratR w l _ _ (fun q => ?_)
  rw [h p q]
  unfold LossOrd.four
  generalize N p q = a
  lib_ring

include w0 in
/-- **the gap inequality** -/
theorem gap (M : A → A → Q) (sM : ∀ x y, M x y = M y x) :
    ratO.le (ratR.mul LossOrd.four (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add (ratR.mul (hs w l (cp w l M M)) (hs w l (cp w l M M))) (ratR.neg (hs w l (cp w l (cp w l M M) (cp w l M M)))))))
      (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add (ratR.mul (hs w l M) (hs w l M)) (ratR.neg (hs w l (cp w l M M)))))
        (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add (ratR.mul (hs w l M) (hs w l M)) (ratR.neg (hs w l (cp w l M M)))))) := by
  have h := hs_cp (ww ratR w w) (px l l) (fun z => ratO.mul_nonneg _ _ (w0 z.1) (w0 z.2)) (wd M) (wd M)
  rw [hs_2 (ww ratR w w) (px l l) _ (wd (cp w l M M)) (cp_wd w l M), hs_wd w l M sM, hs_wd w l (cp w l M M) (cp_sy w l M sM)] at h
  exact h

include w0 in
/-- z² ≥ Z2 -/
theorem low (M : A → A → Q) (sM : ∀ x y, M x y = M y x) : ratO.le ratR.zero (ratR.add (ratR.mul (hs w l M) (hs w l M)) (ratR.neg (hs w l (cp w l M M)))) := by
  have h := hs_nn (ww ratR w w) (px l l) (fun z => ratO.mul_nonneg _ _ (w0 z.1) (w0 z.2)) (wd M)
  rw [hs_wd w l M sM] at h
  exact LossOrd.can _ _ _ LimLe.two_pos (ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (by lib_ring)) h)

include w0 in
/-- the step for three numbers -/
theorem stp (M : A → A → Q) (sM : ∀ x y, M x y = M y x) (ε : Q) (e0 : ratO.le ratR.zero ε) (e1 : ratO.le ε ratR.one)
    (h : ratO.le (ratR.mul (hs w l M) (hs w l M)) (ratR.mul (ratR.add ratR.one ε) (hs w l (cp w l M M)))) :
    ratO.le (ratR.mul (hs w l (cp w l M M)) (hs w l (cp w l M M))) (ratR.mul (ratR.add ratR.one (ratR.mul ε ε)) (hs w l (cp w l (cp w l M M) (cp w l M M)))) := by
  have g := gap w l w0 M sM
  have d := low w l w0 M sM
  have z2 := hs_nn w l w0 (cp w l M M)
  generalize hs w l M = z at *
  generalize hs w l (cp w l M M) = Z at *
  generalize hs w l (cp w l (cp w l M M) (cp w l M M)) = Y at *
  have d1 : ratO.le (ratR.add (ratR.mul z z) (ratR.neg Z)) (ratR.mul ε Z) := of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ h) (by lib_ring)
  have q := PlaqMove.mul_sq ratR ratO _ _ _ _ d (ratO.mul_nonneg _ _ e0 z2) d1 d1
  have ee := ratO.mul_nonneg _ _ e0 e0
  have o := LimLe.one_pos.1
  have e2 : ratO.le ratR.zero (ratR.add ratR.one (ratR.neg (ratR.mul ε ε))) := by
    refine ratO.le_trans _ _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ e0 (to_sub ratR ratO _ _ e1)) (to_sub ratR ratO _ _ e1)) (R2aAbs.leq ratR ratO _ _ ?_)
    lib_ring
  have c1 := ratO.mul_nonneg _ _ (nn_add ratR ratO _ _ o ee) (to_sub ratR ratO _ _ g)
  have c2 := ratO.mul_nonneg _ _ LossOrd.four_nn (ratO.mul_nonneg _ _ (nn_add ratR ratO _ _ o ee) (to_sub ratR ratO _ _ q))
  have c3 := ratO.mul_nonneg _ _ LossOrd.four_nn (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ ee e2) (ratO.mul_nonneg _ _ z2 z2))
  refine LossOrd.can (ratR.mul LossOrd.four (ratR.add ratR.one ratR.one)) _ _ (HomPos.pos_mul _ _ (HomPos.pos_mul _ _ LimLe.two_pos LimLe.two_pos) LimLe.two_pos) ?_
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ c1 c2) c3) ?_
  unfold LossOrd.four
  lib_ring

/-! ## the powers of a kernel -/

variable (V : A → A → Q) (sV : ∀ x y, V x y = V y x)

theorem S_eq (n : Nat) : S w l V (n + n + 1) = hs w l (cp w l (pow ratR w V l n) (pow ratR w V l n)) :=
  I_cg ratR w l _ _ (fun p => I_cg ratR w l _ _ (fun q => by
    rw [PowSym.sg ratR w l V n n p q]
    rfl))

include sV in
theorem T_eq (n : Nat) : T w l V (n + n + 1) = S w l V n := (LossOrd.hs_tr w l V n sV).symm

include w0 sV in
/-- **the excess of the loss is squared** -/
theorem los_dbl (n : Nat) (ε : Q) (e0 : ratO.le ratR.zero ε) (e1 : ratO.le ε ratR.one) (h : Los w l V (n + n + 1) (ratR.add ratR.one ε)) :
    Los w l V (n + n + 1 + (n + n + 1) + 1) (ratR.add ratR.one (ratR.mul ε ε)) := by
  refine ⟨nn_add ratR ratO _ _ LimLe.one_pos.1 (ratO.mul_nonneg _ _ e0 e0), ?_⟩
  have k := h.2
  rw [T_eq w l V sV n, S_eq w l V n] at k
  have s := stp w l w0 (pow ratR w V l n) (PowSym.sy ratR w l V sV n) ε e0 e1 k
  have e : hs w l (cp w l (cp w l (pow ratR w V l n) (pow ratR w V l n)) (cp w l (pow ratR w V l n) (pow ratR w V l n))) = S w l V (n + n + 1 + (n + n + 1) + 1) := by
    rw [S_eq w l V (n + n + 1)]
    have a : ∀ p q, cp w l (pow ratR w V l n) (pow ratR w V l n) p q = pow ratR w V l (n + n + 1) p q := fun p q => (PowSym.sg ratR w l V n n p q).symm
    refine I_cg ratR w l _ _ (fun p => I_cg ratR w l _ _ (fun q => ?_))
    have b : cp w l (cp w l (pow ratR w V l n) (pow ratR w V l n)) (cp w l (pow ratR w V l n) (pow ratR w V l n)) p q = cp w l (pow ratR w V l (n + n + 1)) (pow ratR w V l (n + n + 1)) p q :=
      I_cg ratR w l _ _ (fun z => by rw [a p z, a z q])
    rw [b]
  rw [e, ← S_eq w l V n] at s
  rw [T_eq w l V sV (n + n + 1)]
  exact s

/-- the number of steps after j doublings -/
def dx (n : Nat) : Nat → Nat
  | 0 => n
  | j + 1 => dx n j + dx n j + 1

include w0 sV in
/-- **after j doublings** -/
theorem los_it (n : Nat) (ε : Q) (e0 : ratO.le ratR.zero ε) (e1 : ratO.le ε ratR.one) (h : Los w l V (dx n 1) (ratR.add ratR.one ε)) :
    ∀ j, Los w l V (dx n (j + 1)) (ratR.add ratR.one (pw ε j))
  | 0 => h
  | j + 1 => los_dbl w l w0 V sV (dx n j) (pw ε j) (pw_nn ε e0 j) (pw_one ε e0 e1 j) (los_it n ε e0 e1 h j)

end

end WedFin

#print axioms WedFin.cs
#print axioms WedFin.hs_cp
#print axioms WedFin.hs_wd
#print axioms WedFin.gap
#print axioms WedFin.los_dbl
#print axioms WedFin.los_it
#print axioms WedFin.lin
#print axioms WedFin.hs_nn
#print axioms WedFin.two_eq
#print axioms WedFin.dbl
#print axioms WedFin.cp_wd
#print axioms WedFin.cp_sy
#print axioms WedFin.hs_2
#print axioms WedFin.low
#print axioms WedFin.stp
#print axioms WedFin.S_eq
#print axioms WedFin.T_eq
