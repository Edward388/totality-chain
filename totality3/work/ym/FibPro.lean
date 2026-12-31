/-
  ym/FibPro — T45, CL1-b3 (Band0, region of BandP, step 47m-10d): the mean of the ratio for a product of modes.
    sw       the order of two finite sums is exchanged
    mu       a double sum of a product is the product of the sums
    mk_mu    **the closed paths of a product of two systems: the product of their sums**
    Mn B     the mean of the ratio G at the first time is at most B
    mn_mu    **Mn B and Mn B' give Mn (B B') for the product of the systems and of the ratios**
    mn_gm    for a symmetric M ≥ 0 the condition of ym/FibAve.ave holds with 2 B
  So for independent modes the bounds of the modes are multiplied, and the product of ym/ModeShell.shells can be used if the bound of a mode in the shell i is
  1 + ε^(2^i).  That bound for one mode, and the comparison of the slice with a product of modes, are not proved here.
  Finite sums over every ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.FibAve
import ym.PushProd

namespace FibPro

open YMChain UVRec GaussSum CellLoss
open FibOne (mk3)
open PushProd (ww rr px sm_px)
open TwGroup (mul2)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem sm_z {A : Type} (l : List A) : sm K (fun _ : A => K.zero) l = K.zero := by
  refine (sm_cg K (fun _ => K.zero) (fun _ => K.mul K.zero K.zero) (fun _ => by lib_ring) l).trans ((sm_sc K K.zero (fun _ => K.zero) l).trans ?_)
  generalize sm K (fun _ : A => K.zero) l = s
  lib_ring

theorem sw {A B : Type} (H : A → B → R) (m : List B) : ∀ l : List A, sm K (fun a => sm K (H a) m) l = sm K (fun b => sm K (fun a => H a b) l) m
  | [] => (sm_z K m).symm
  | a :: l => by
    show K.add (sm K (H a) m) (sm K (fun a => sm K (H a) m) l) = sm K (fun b => K.add (H a b) (sm K (fun a => H a b) l)) m
    rw [sw H m l]
    exact (sm_ad K (H a) (fun b => sm K (fun a => H a b) l) m).symm

theorem mu {A B : Type} (f : A → R) (g : B → R) (l : List A) (m : List B) : sm K (fun x => sm K (fun y => K.mul (f x) (g y)) m) l = K.mul (sm K f l) (sm K g m) := by
  refine (sm_cg K (fun x => sm K (fun y => K.mul (f x) (g y)) m) (fun x => K.mul (sm K g m) (f x)) (fun x => (sm_sc K (f x) g m).trans (K.mul_comm _ _)) l).trans ?_
  exact (sm_sc K (sm K g m) f l).trans (K.mul_comm _ _)

/-- the product of two functions -/
def ts {A B : Type} (f : A → R) (g : B → R) (p : A × B) : R := K.mul (f p.1) (g p.2)

theorem sm_ts {A B : Type} (f : A → R) (g : B → R) (l : List A) (m : List B) : sm K (ts K f g) (px m l) = K.mul (sm K f l) (sm K g m) :=
  (sm_px K (ts K f g) m l).trans (mu K f g l m)

variable {Y Z Y' Z' : Type} (l : List Z) (M : Z → Z → R) (l' : List Z') (M' : Z' → Z' → R)

/-- **the closed paths of a product** -/
theorem mk_mu (a b : Z → R) (a' b' : Z' → R) : mk3 K (px l' l) (rr K M M') (ts K a a') (ts K b b') = K.mul (mk3 K l M a b) (mk3 K l' M' a' b') := by
  have i : ∀ p : Z × Z', sm K (fun q => K.mul (K.mul (ts K a a' p) (rr K M M' p q)) (ts K b b' q)) (px l' l) =
      ts K (fun z => sm K (fun z' => K.mul (K.mul (a z) (M z z')) (b z')) l) (fun z => sm K (fun z' => K.mul (K.mul (a' z) (M' z z')) (b' z')) l') p := fun p => by
    refine Eq.trans (sm_cg K (fun q => K.mul (K.mul (ts K a a' p) (rr K M M' p q)) (ts K b b' q))
      (ts K (fun z' => K.mul (K.mul (a p.1) (M p.1 z')) (b z')) (fun z' => K.mul (K.mul (a' p.2) (M' p.2 z')) (b' z'))) (fun q => ?_) (px l' l)) (sm_ts K _ _ l l')
    show K.mul (K.mul (K.mul (a p.1) (a' p.2)) (K.mul (M p.1 q.1) (M' p.2 q.2))) (K.mul (b q.1) (b' q.2)) =
      K.mul (K.mul (K.mul (a p.1) (M p.1 q.1)) (b q.1)) (K.mul (K.mul (a' p.2) (M' p.2 q.2)) (b' q.2))
    generalize a p.1 = x1
    generalize a' p.2 = x2
    generalize M p.1 q.1 = x3
    generalize M' p.2 q.2 = x4
    generalize b q.1 = x5
    generalize b' q.2 = x6
    lib_ring
  exact (sm_cg K _ _ i (px l' l)).trans (sm_ts K _ _ l l')

variable (A : Y → Z → R) (w : Y → R) (ly : List Y) (A' : Y' → Z' → R) (w' : Y' → R) (ly' : List Y')

/-- the product of the outer kernels -/
def tk (F : Y → Z → R) (F' : Y' → Z' → R) (y : Y × Y') (z : Z × Z') : R := K.mul (F y.1 z.1) (F' y.2 z.2)

/-- the sum of the closed paths with the outer kernels F and A -/
def Tr (F : Y → Z → R) : R := sm K (fun y => K.mul (w y) (mk3 K l M (F y) (A y))) ly

/-- **the mean of the ratio is at most B** -/
def Mn (G : Y → Z → R) (B : R) : Prop := O.le (Tr K l M A w ly (fun y z => K.mul (G y z) (A y z))) (K.mul B (Tr K l M A w ly A))

theorem tr_mu (F : Y → Z → R) (F' : Y' → Z' → R) :
    Tr K (px l' l) (rr K M M') (tk K A A') (ww K w w') (px ly' ly) (tk K F F') = K.mul (Tr K l M A w ly F) (Tr K l' M' A' w' ly' F') := by
  refine Eq.trans (sm_cg K (fun y => K.mul (ww K w w' y) (mk3 K (px l' l) (rr K M M') (tk K F F' y) (tk K A A' y)))
    (ts K (fun y => K.mul (w y) (mk3 K l M (F y) (A y))) (fun y => K.mul (w' y) (mk3 K l' M' (F' y) (A' y)))) (fun y => ?_) (px ly' ly)) (sm_ts K _ _ ly ly')
  have e : mk3 K (px l' l) (rr K M M') (tk K F F' y) (tk K A A' y) = K.mul (mk3 K l M (F y.1) (A y.1)) (mk3 K l' M' (F' y.2) (A' y.2)) :=
    mk_mu K l M l' M' (F y.1) (A y.1) (F' y.2) (A' y.2)
  rw [e]
  show K.mul (K.mul (w y.1) (w' y.2)) _ = K.mul (K.mul (w y.1) _) (K.mul (w' y.2) _)
  generalize mk3 K l M (F y.1) (A y.1) = x1
  generalize mk3 K l' M' (F' y.2) (A' y.2) = x2
  generalize w y.1 = x3
  generalize w' y.2 = x4
  lib_ring

theorem mk_nn (M0 : ∀ z z', O.le K.zero (M z z')) (a b : Z → R) (a0 : ∀ z, O.le K.zero (a z)) (b0 : ∀ z, O.le K.zero (b z)) : O.le K.zero (mk3 K l M a b) :=
  sm_nn K O _ l (fun z _ => sm_nn K O _ l (fun z' _ => O.mul_nonneg _ _ (O.mul_nonneg _ _ (a0 z) (M0 z z')) (b0 z')))

theorem tr_nn (M0 : ∀ z z', O.le K.zero (M z z')) (A0 : ∀ y z, O.le K.zero (A y z)) (w0 : ∀ y, O.le K.zero (w y)) (F : Y → Z → R) (F0 : ∀ y z, O.le K.zero (F y z)) :
    O.le K.zero (Tr K l M A w ly F) :=
  sm_nn K O _ ly (fun y _ => O.mul_nonneg _ _ (w0 y) (mk_nn K O l M M0 _ _ (F0 y) (A0 y)))

/-- **the bounds of the means are multiplied** -/
theorem mn_mu (M0 : ∀ z z', O.le K.zero (M z z')) (A0 : ∀ y z, O.le K.zero (A y z)) (w0 : ∀ y, O.le K.zero (w y)) (M0' : ∀ z z', O.le K.zero (M' z z'))
    (A0' : ∀ y z, O.le K.zero (A' y z)) (w0' : ∀ y, O.le K.zero (w' y)) (G : Y → Z → R) (G' : Y' → Z' → R) (G0 : ∀ y z, O.le K.zero (G y z)) (G0' : ∀ y z, O.le K.zero (G' y z))
    (B B' : R) (h : Mn K O l M A w ly G B) (h' : Mn K O l' M' A' w' ly' G' B') :
    Mn K O (px l' l) (rr K M M') (tk K A A') (ww K w w') (px ly' ly) (tk K G G') (K.mul B B') := by
  have e : Tr K (px l' l) (rr K M M') (tk K A A') (ww K w w') (px ly' ly) (fun y z => K.mul (tk K G G' y z) (tk K A A' y z)) =
      Tr K (px l' l) (rr K M M') (tk K A A') (ww K w w') (px ly' ly) (tk K (fun y z => K.mul (G y z) (A y z)) (fun y z => K.mul (G' y z) (A' y z))) := by
    refine sm_cg K _ _ (fun y => congrArg (K.mul (ww K w w' y)) (sm_cg K _ _ (fun z => sm_cg K _ _ (fun z' => ?_) _) _)) _
    refine congrArg (fun t => K.mul (K.mul t (rr K M M' z z')) (tk K A A' y z')) ?_
    show K.mul (K.mul (G y.1 z.1) (G' y.2 z.2)) (K.mul (A y.1 z.1) (A' y.2 z.2)) = K.mul (K.mul (G y.1 z.1) (A y.1 z.1)) (K.mul (G' y.2 z.2) (A' y.2 z.2))
    generalize G y.1 z.1 = x1
    generalize G' y.2 z.2 = x2
    generalize A y.1 z.1 = x3
    generalize A' y.2 z.2 = x4
    lib_ring
  unfold Mn
  rw [e, tr_mu, tr_mu]
  have a := mul2 K O _ _ _ _ (tr_nn K O l M A w ly M0 A0 w0 _ (fun y z => O.mul_nonneg _ _ (G0 y z) (A0 y z)))
    (tr_nn K O l' M' A' w' ly' M0' A0' w0' _ (fun y z => O.mul_nonneg _ _ (G0' y z) (A0' y z))) h h'
  refine O.le_trans _ _ _ a (R2aAbs.leq K O _ _ ?_)
  generalize Tr K l M A w ly A = x1
  generalize Tr K l' M' A' w' ly' A' = x2
  lib_ring

/-- the two times have the same mean -/
theorem mk_sy (Ms : ∀ z z', M z z' = M z' z) (a b : Z → R) : mk3 K l M a b = mk3 K l M b a := by
  refine (sw K (fun z z' => K.mul (K.mul (a z) (M z z')) (b z')) l l).trans (sm_cg K _ _ (fun z' => sm_cg K _ _ (fun z => ?_) l) l)
  show K.mul (K.mul (a z) (M z z')) (b z') = K.mul (K.mul (b z') (M z' z)) (a z)
  rw [Ms z z']
  generalize M z' z = x1
  generalize a z = x2
  generalize b z' = x3
  lib_ring

/-- **the condition of ym/FibAve.ave** -/
theorem mn_gm (Ms : ∀ z z', M z z' = M z' z) (G : Y → Z → R) (B : R) (h : Mn K O l M A w ly G B) :
    O.le (sm K (fun y => K.mul (w y) (FibAve.gm K l M A G y)) ly) (K.mul (K.add B B) (sm K (fun y => K.mul (w y) (mk3 K l M (A y) (A y))) ly)) := by
  have e : ∀ y, FibAve.gm K l M A G y = K.add (mk3 K l M (fun z => K.mul (G y z) (A y z)) (A y)) (mk3 K l M (fun z => K.mul (G y z) (A y z)) (A y)) := fun y => by
    refine Eq.trans ?_ (congrArg (K.add (mk3 K l M (fun z => K.mul (G y z) (A y z)) (A y))) (mk_sy K l M Ms (A y) (fun z => K.mul (G y z) (A y z))))
    refine Eq.trans (sm_cg K _ (fun z => K.add (sm K (fun z' => K.mul (K.mul (K.mul (G y z) (A y z)) (M z z')) (A y z')) l)
      (sm K (fun z' => K.mul (K.mul (A y z) (M z z')) (K.mul (G y z') (A y z'))) l)) (fun z => ?_) l) (sm_ad K _ _ l)
    refine Eq.trans (sm_cg K _ (fun z' => K.add (K.mul (K.mul (K.mul (G y z) (A y z)) (M z z')) (A y z')) (K.mul (K.mul (A y z) (M z z')) (K.mul (G y z') (A y z')))) (fun z' => ?_) l) (sm_ad K _ _ l)
    show K.mul (K.mul (K.mul (A y z) (M z z')) (A y z')) (K.add (G y z) (G y z')) = _
    generalize A y z = x1
    generalize A y z' = x2
    generalize M z z' = x3
    generalize G y z = x4
    generalize G y z' = x5
    lib_ring
  have a : sm K (fun y => K.mul (w y) (FibAve.gm K l M A G y)) ly = K.add (Tr K l M A w ly (fun y z => K.mul (G y z) (A y z))) (Tr K l M A w ly (fun y z => K.mul (G y z) (A y z))) := by
    refine Eq.trans (sm_cg K _ (fun y => K.add (K.mul (w y) (mk3 K l M (fun z => K.mul (G y z) (A y z)) (A y))) (K.mul (w y) (mk3 K l M (fun z => K.mul (G y z) (A y z)) (A y)))) (fun y => ?_) ly) (sm_ad K _ _ ly)
    show K.mul (w y) (FibAve.gm K l M A G y) = _
    rw [e y]
    generalize mk3 K l M (fun z => K.mul (G y z) (A y z)) (A y) = x1
    generalize w y = x2
    lib_ring
  rw [a]
  refine of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ h) (to_sub K O _ _ h)) ?_
  show K.add (K.mul (K.add B B) (Tr K l M A w ly A)) (K.neg (K.add (Tr K l M A w ly (fun y z => K.mul (G y z) (A y z))) (Tr K l M A w ly (fun y z => K.mul (G y z) (A y z))))) = _
  generalize Tr K l M A w ly (fun y z => K.mul (G y z) (A y z)) = x1
  generalize Tr K l M A w ly A = x2
  lib_ring

end FibPro
#print axioms FibPro.sm_z
#print axioms FibPro.sw
#print axioms FibPro.mu
#print axioms FibPro.sm_ts
#print axioms FibPro.mk_mu
#print axioms FibPro.tr_mu
#print axioms FibPro.mk_nn
#print axioms FibPro.tr_nn
#print axioms FibPro.mn_mu
#print axioms FibPro.mk_sy
#print axioms FibPro.mn_gm
