/-
  ym/GridSum — T45, CL1-b3 (Band0, the change of the loss in β, step 47m-17l14o): products and sums over the plaquettes of a grid of sites (ym/GridLst).
    vm_gr    the product of the defects of gr m is the product of their m-th powers over gr 1
    gr_len   the number of the plaquettes of gr 1
    Cv X a   sums of functions ≥ 0 over X are at most those over 0, ..., a − 1;  cv_rng, cv_ods  for all numbers and for the odd numbers
    se_le    **the sum of β (1 − w_p) over the plaquettes of the grid is at most the same sum over all plaquettes of the box**
    pow_ex   **(β^m / m!)^(number of plaquettes) Π (1 − w_p)^m ≤ Π ex N (β (1 − w_p))** for m ≤ N
  BandPlaq.PlaqB, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.GridLst
import ym.ActNear

namespace GridSum

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing LatKer LimLe
open TwistGap
open TwistBox (St pls rg)
open GBox (stG InS nx pt pl)
open UVRec (to_sub of_cert nn_add)
open LinkIntegral (pwR)
open ExpRat (cfQ)
open ExpGain (ex ex_nn)
open ExpBump (o1 pe se pw0 term)
open ObsSwap (Oz)
open DefSwap (vD df1)
open GridLst
open ActNear (K re4_nn)

section
variable (s : St) (u : St → Nat → H4 Q)

/-- the defect of a plaquette -/
def de (e : St × (Nat × Nat)) : Q := df1 (pt s s1 ratR.one u e.1 e.2)

/-- the product of the m-th powers -/
def vm (m : Nat) : Oz → Q
  | [] => ratR.one
  | e :: l => ratR.mul (pwR ratR (de s u e) m) (vm m l)

theorem vm_ap (m : Nat) (l' : Oz) : ∀ l : Oz, vm s u m (l ++ l') = ratR.mul (vm s u m l) (vm s u m l')
  | [] => (ratR.one_mul _).symm
  | e :: l => by
    show ratR.mul _ (vm s u m (l ++ l')) = ratR.mul (ratR.mul _ (vm s u m l)) (vm s u m l')
    rw [vm_ap m l' l]
    exact (ratR.mul_assoc _ _ _).symm

theorem vm_bd (m : Nat) (F : Nat → Oz) : ∀ X, vm s u m (bd F X) = pl' (fun x => vm s u m (F x)) X
  | [] => rfl
  | x :: X => by
    show vm s u m (F x ++ bd F X) = ratR.mul (vm s u m (F x)) (pl' (fun x => vm s u m (F x)) X)
    rw [vm_ap, vm_bd m F X]

theorem vd_rep (e : St × (Nat × Nat)) : ∀ m, vD s s1 u (rep e m) = pwR ratR (de s u e) m
  | 0 => rfl
  | m + 1 => by
    show ratR.mul (de s u e) (vD s s1 u (rep e m)) = ratR.mul (pwR ratR (de s u e) m) (de s u e)
    rw [vd_rep e m]
    exact ratR.mul_comm _ _

/-- **the powers** -/
theorem vm_gr (m : Nat) (X Y Z T : List Nat) (p : Nat × Nat) : vD s s1 u (gr m X Y Z T p) = vm s u m (gr 1 X Y Z T p) := by
  unfold gr
  refine (vd_bd s s1 u _ T).trans (Eq.trans (pl_ext _ _ (fun t => ?_) T) (vm_bd s u m _ T).symm)
  refine (vd_bd s s1 u _ Z).trans (Eq.trans (pl_ext _ _ (fun z => ?_) Z) (vm_bd s u m _ Z).symm)
  refine (vd_bd s s1 u _ Y).trans (Eq.trans (pl_ext _ _ (fun y => ?_) Y) (vm_bd s u m _ Y).symm)
  refine (vd_bd s s1 u _ X).trans (Eq.trans (pl_ext _ _ (fun x => ?_) X) (vm_bd s u m _ X).symm)
  refine (vd_rep s u _ m).trans ?_
  show _ = ratR.mul (pwR ratR (de s u ((x, y, z, t), p)) m) ratR.one
  generalize pwR ratR (de s u ((x, y, z, t), p)) m = a
  lib_ring
end

/-! ## the number of the plaquettes -/

theorem bd_len {A : Type} (F : Nat → List A) (n : Nat) (h : ∀ x, (F x).length = n) : ∀ X : List Nat, (bd F X).length = X.length * n
  | [] => by
    show 0 = 0 * n
    lib_nat
  | x :: X => by
    show (F x ++ bd F X).length = (X.length + 1) * n
    rw [ActLog.lapp, h x, bd_len F n h X]
    lib_nat

theorem gr_len (X Y Z T : List Nat) (p : Nat × Nat) : (gr 1 X Y Z T p).length = T.length * (Z.length * (Y.length * (X.length * 1))) :=
  bd_len _ _ (fun _ => bd_len _ _ (fun _ => bd_len _ _ (fun _ => bd_len _ 1 (fun _ => rfl) X) Y) Z) T

theorem rng_len : ∀ n j, (rng j n).length = n
  | 0, _ => rfl
  | n + 1, j => congrArg (· + 1) (rng_len n (j + 1))
theorem ods_len : ∀ n j, (ods j n).length = n
  | 0, _ => rfl
  | n + 1, j => congrArg (· + 1) (ods_len n (j + 1 + 1))

/-! ## sums over parts of a side -/

def Cv (X : List Nat) (a : Nat) : Prop := ∀ f : Nat → Q, (∀ x, ratO.le ratR.zero (f x)) → ratO.le (ss f X) (ss f (rg a))

theorem ss_rng (f : Nat → Q) : ∀ n j, ss f (rng j n) = ss (fun x => f (j + x)) (rg n)
  | 0, _ => rfl
  | n + 1, j => by
    rw [PlaqMean.ss_low]
    show ratR.add (f j) (ss f (rng (j + 1) n)) = _
    rw [ss_rng f n (j + 1), LatKer.ss_ext (fun x => f (j + 1 + x)) (fun x => f (j + (x + 1))) (rg n) (fun x _ => congrArg f (by lib_nat))]
    exact ratR.add_comm _ _

theorem ss_ods (f : Nat → Q) (h : ∀ x, ratO.le ratR.zero (f x)) : ∀ n j, ratO.le (ss f (ods j n)) (ss (fun x => f (j + x)) (rg (n + n)))
  | 0, _ => ratO.le_refl _
  | n + 1, j => by
    rw [show n + 1 + (n + 1) = n + n + 1 + 1 by lib_nat, PlaqMean.ss_low, PlaqMean.ss_low]
    have a := ss_ods f h n (j + 1 + 1)
    rw [LatKer.ss_ext (fun x => f (j + 1 + 1 + x)) (fun x => f (j + (x + 1 + 1))) (rg (n + n)) (fun x _ => congrArg f (by lib_nat))] at a
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ a) (h (j + 0))) (Eq.symm ?_)
    show _ = ratR.add (ratR.add (ratR.add (ss (fun x => f (j + (x + 1 + 1))) (rg (n + n))) (f (j + 1))) (f (j + 0))) (ratR.neg (ratR.add (f (j + 1)) (ss f (ods (j + 1 + 1) n))))
    generalize ss (fun x => f (j + (x + 1 + 1))) (rg (n + n)) = x1
    generalize ss f (ods (j + 1 + 1) n) = x2
    generalize f (j + 1) = x3
    generalize f (j + 0) = x4
    lib_ring

theorem cv_rng (n : Nat) : Cv (rng 0 n) n := fun f _ => R2aAbs.leq ratR ratO _ _ ((ss_rng f n 0).trans (LatKer.ss_ext _ _ _ (fun x _ => congrArg f (Nat.zero_add x))))
theorem cv_ods (n : Nat) : Cv (ods 0 n) (n + n) := fun f h => ratO.le_trans _ _ _ (ss_ods f h n 0) (R2aAbs.leq ratR ratO _ _ (LatKer.ss_ext _ _ _ (fun x _ => congrArg f (Nat.zero_add x))))

/-- the order of four sums -/
theorem ss4 (f : Nat → Nat → Nat → Nat → Q) (X Y Z T : List Nat) :
    ss (fun t => ss (fun z => ss (fun y => ss (fun x => f x y z t) X) Y) Z) T = ss (fun x => ss (fun y => ss (fun z => ss (fun t => f x y z t) T) Z) Y) X := by
  refine (LatKer.ss_ext _ _ T (fun t _ => (LatKer.ss_ext _ _ Z (fun z _ => GBox.ss_comm (fun y x => f x y z t) Y X)).trans (GBox.ss_comm (fun z x => ss (fun y => f x y z t) Y) Z X))).trans ?_
  refine (GBox.ss_comm (fun t x => ss (fun z => ss (fun y => f x y z t) Y) Z) T X).trans (LatKer.ss_ext _ _ X (fun x _ => ?_))
  refine (LatKer.ss_ext _ _ T (fun t _ => GBox.ss_comm (fun z y => f x y z t) Z Y)).trans ?_
  refine (GBox.ss_comm (fun t y => ss (fun z => f x y z t) Z) T Y).trans (LatKer.ss_ext _ _ Y (fun y _ => ?_))
  exact GBox.ss_comm (fun t z => f x y z t) T Z

/-- **a grid is a part of the box** -/
theorem cv4 (a b c d : Nat) (X Y Z T : List Nat) (hX : Cv X a) (hY : Cv Y b) (hZ : Cv Z c) (hT : Cv T d) (f : St → Q) (h : ∀ z, ratO.le ratR.zero (f z)) :
    ratO.le (ss (fun t => ss (fun z => ss (fun y => ss (fun x => f (x, y, z, t)) X) Y) Z) T) (ss f (stG (a, b, c, d))) := by
  have n1 : ∀ (A : List Nat) y z t, ratO.le ratR.zero (ss (fun x => f (x, y, z, t)) A) := fun A y z t => StartSmall.ss_nn _ (fun x => h _) A
  have n2 : ∀ (A B : List Nat) z t, ratO.le ratR.zero (ss (fun y => ss (fun x => f (x, y, z, t)) A) B) := fun A B z t => StartSmall.ss_nn _ (fun y => n1 A y z t) B
  have n3 : ∀ (A B C : List Nat) t, ratO.le ratR.zero (ss (fun z => ss (fun y => ss (fun x => f (x, y, z, t)) A) B) C) := fun A B C t => StartSmall.ss_nn _ (fun z => n2 A B z t) C
  rw [GBox.ss_st, ← ss4 (fun x y z t => f (x, y, z, t))]
  refine ratO.le_trans _ _ _ (SymBg.ss_le _ (fun t => ss (fun z => ss (fun y => ss (fun x => f (x, y, z, t)) (rg a)) (rg b)) (rg c)) T (fun t _ => ?_)) (hT _ (n3 (rg a) (rg b) (rg c)))
  refine ratO.le_trans _ _ _ (SymBg.ss_le _ (fun z => ss (fun y => ss (fun x => f (x, y, z, t)) (rg a)) (rg b)) Z (fun z _ => ?_)) (hZ _ (fun z => n2 (rg a) (rg b) z t))
  refine ratO.le_trans _ _ _ (SymBg.ss_le _ (fun y => ss (fun x => f (x, y, z, t)) (rg a)) Y (fun y _ => ?_)) (hY _ (fun y => n1 (rg a) y z t))
  exact hX _ (fun x => h _)

/-! ## the exponents -/

section
variable (s : St) (β : Q) (u : St → Nat → H4 Q)

/-- the exponents of the plaquettes of a list -/
def xs : Oz → List Q
  | [] => []
  | e :: l => ratR.mul β (de s u e) :: xs l

theorem se_ap (l' : Oz) : ∀ l : Oz, se (xs s β u (l ++ l')) = ratR.add (se (xs s β u l)) (se (xs s β u l'))
  | [] => (ratR.zero_add _).symm
  | e :: l => by
    show ratR.add _ (se (xs s β u (l ++ l'))) = ratR.add (ratR.add _ (se (xs s β u l))) (se (xs s β u l'))
    rw [se_ap l' l]
    exact (ratR.add_assoc _ _ _).symm

theorem se_bd (F : Nat → Oz) : ∀ X, se (xs s β u (bd F X)) = ss (fun x => se (xs s β u (F x))) X
  | [] => rfl
  | x :: X => by
    show se (xs s β u (F x ++ bd F X)) = ratR.add (se (xs s β u (F x))) (ss (fun x => se (xs s β u (F x))) X)
    rw [se_ap, se_bd F X]

theorem se_gr (X Y Z T : List Nat) (p : Nat × Nat) : se (xs s β u (gr 1 X Y Z T p)) = ss (fun t => ss (fun z => ss (fun y => ss (fun x => ratR.mul β (de s u ((x, y, z, t), p))) X) Y) Z) T := by
  unfold gr
  refine (se_bd s β u _ T).trans (LatKer.ss_ext _ _ T (fun t _ => ?_))
  refine (se_bd s β u _ Z).trans (LatKer.ss_ext _ _ Z (fun z _ => ?_))
  refine (se_bd s β u _ Y).trans (LatKer.ss_ext _ _ Y (fun y _ => ?_))
  refine (se_bd s β u _ X).trans (LatKer.ss_ext _ _ X (fun x _ => ?_))
  show ratR.add (ratR.mul β (de s u ((x, y, z, t), p))) ratR.zero = _
  generalize ratR.mul β (de s u ((x, y, z, t), p)) = a
  lib_ring

theorem de_pl (e : St × (Nat × Nat)) : de s u e = ratR.add ratR.one (ratR.neg (pl s u e.1 e.2.1 e.2.2)) := by
  show ratR.add ratR.one (ratR.neg (ratR.mul (ratR.mul ratR.one ratR.one) (pl s u e.1 e.2.1 e.2.2))) = _
  generalize pl s u e.1 e.2.1 e.2.2 = a
  lib_ring

/-- one term of a sum -/
theorem ss_in {A : Type} (f : A → Q) (h : ∀ a, ratO.le ratR.zero (f a)) : ∀ (l : List A) (a : A), a ∈ l → ratO.le (f a) (ss f l)
  | [], _, k => nomatch k
  | b :: l, a, k => by
    cases k with
    | head => exact of_cert ratR ratO _ _ _ (StartSmall.ss_nn f h l) (by
        show ratR.add (ratR.add (f _) (ss f l)) (ratR.neg (f _)) = _
        generalize ss f l = x
        generalize f _ = y
        lib_ring)
    | tail _ k => exact ratO.le_trans _ _ _ (ss_in f h l a k) (of_cert ratR ratO _ _ _ (h b) (by
        show ratR.add (ratR.add (f b) (ss f l)) (ratR.neg (ss f l)) = _
        generalize ss f l = x
        generalize f b = y
        lib_ring))

variable (hu : ∀ z μ, qn ratR (u z μ) = ratR.one) (hβ : ratO.le ratR.zero β)

include hu in
theorem de_nn (e : St × (Nat × Nat)) : ratO.le ratR.zero (de s u e) := by
  rw [de_pl]
  exact re4_nn _ _ _ _ (hu _ _) (hu _ _) (hu _ _) (hu _ _)
end

section
variable (a b c d : Nat) (β : Q) (u : St → Nat → H4 Q) (hu : ∀ z μ, qn ratR (u z μ) = ratR.one) (hβ : ratO.le ratR.zero β)

include hu hβ in
/-- **the sum over the grid is a part of the action** -/
theorem se_le (X Y Z T : List Nat) (hX : Cv X a) (hY : Cv Y b) (hZ : Cv Z c) (hT : Cv T d) (p : Nat × Nat) (hp : p ∈ pls) :
    ratO.le (se (xs (a, b, c, d) β u (gr 1 X Y Z T p))) (K (a, b, c, d) β u) := by
  have nn : ∀ (z : St) (q : Nat × Nat), ratO.le ratR.zero (ratR.mul β (ratR.add ratR.one (ratR.neg (pl (a, b, c, d) u z q.1 q.2)))) :=
    fun z q => ratO.mul_nonneg _ _ hβ (re4_nn _ _ _ _ (hu _ _) (hu _ _) (hu _ _) (hu _ _))
  rw [se_gr]
  refine ratO.le_trans _ _ _ (cv4 a b c d X Y Z T hX hY hZ hT (fun z => ratR.mul β (de (a, b, c, d) u (z, p))) (fun z => ratO.mul_nonneg _ _ hβ (de_nn (a, b, c, d) u hu (z, p)))) ?_
  unfold K
  rw [GBox.ss_comm]
  refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (LatKer.ss_ext _ _ _ (fun z _ => congrArg (ratR.mul β) (de_pl (a, b, c, d) u (z, p)))))
    (ss_in (fun q : Nat × Nat => ss (fun z => ratR.mul β (ratR.add ratR.one (ratR.neg (pl (a, b, c, d) u z q.1 q.2)))) (stG (a, b, c, d))) (fun q => StartSmall.ss_nn _ (fun z => nn z q) _) pls p hp)
end

section
variable (s : St) (β : Q) (u : St → Nat → H4 Q) (hu : ∀ z μ, qn ratR (u z μ) = ratR.one) (hβ : ratO.le ratR.zero β)

include hu in
theorem vm_nn (m : Nat) : ∀ l : Oz, ratO.le ratR.zero (vm s u m l)
  | [] => o1
  | e :: l => ratO.mul_nonneg _ _ (pw0 _ (de_nn s u hu e) m) (vm_nn m l)

include hu hβ in
/-- **the powers against the exponentials** -/
theorem pow_ex (m d : Nat) : ∀ l : Oz, ratO.le (ratR.mul (pwR ratR (ratR.mul (cfQ m) (pwR ratR β m)) l.length) (vm s u m l)) (pe (m + d) (xs s β u l))
  | [] => R2aAbs.leq ratR ratO _ _ (ratR.one_mul _)
  | e :: l => by
    have x0 := ratO.mul_nonneg _ _ hβ (de_nn s u hu e)
    have h1 := term _ x0 m d
    rw [FamLim.pw_mulR] at h1
    have h2 := pow_ex m d l
    have c0 := ratO.mul_nonneg _ _ (ExpRat.cfQ_nn m) (pw0 _ hβ m)
    have a1 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (pw0 _ c0 l.length) (vm_nn s u hu m l)) (to_sub ratR ratO _ _ h1)
    have a2 := ratO.mul_nonneg _ _ (ex_nn (m + d) _ x0) (to_sub ratR ratO _ _ h2)
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ a1 a2) (Eq.symm ?_)
    show _ = ratR.add (ratR.mul (ex (m + d) (ratR.mul β (de s u e))) (pe (m + d) (xs s β u l))) (ratR.neg (ratR.mul (ratR.mul (pwR ratR (ratR.mul (cfQ m) (pwR ratR β m)) l.length) (ratR.mul (cfQ m) (pwR ratR β m)))
      (ratR.mul (pwR ratR (de s u e) m) (vm s u m l))))
    generalize pwR ratR (ratR.mul (cfQ m) (pwR ratR β m)) l.length = y1
    generalize ex (m + d) (ratR.mul β (de s u e)) = y2
    generalize pe (m + d) (xs s β u l) = y3
    generalize vm s u m l = y4
    generalize pwR ratR (de s u e) m = y5
    generalize pwR ratR β m = y6
    generalize cfQ m = y7
    lib_ring
end

end GridSum
#print axioms GridSum.vm_ap
#print axioms GridSum.vm_bd
#print axioms GridSum.vd_rep
#print axioms GridSum.vm_gr
#print axioms GridSum.bd_len
#print axioms GridSum.gr_len
#print axioms GridSum.rng_len
#print axioms GridSum.ods_len
#print axioms GridSum.ss_rng
#print axioms GridSum.ss_ods
#print axioms GridSum.cv_rng
#print axioms GridSum.cv_ods
#print axioms GridSum.ss4
#print axioms GridSum.cv4
#print axioms GridSum.se_ap
#print axioms GridSum.se_bd
#print axioms GridSum.se_gr
#print axioms GridSum.de_pl
#print axioms GridSum.ss_in
#print axioms GridSum.de_nn
#print axioms GridSum.se_le
#print axioms GridSum.vm_nn
#print axioms GridSum.pow_ex
