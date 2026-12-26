/-
  ym/RepKer — T45, CL3, connected correlations, step 12a: two copies of the slice.
  On pairs (x, x') of slices, tn A B is A(x, y) B(x', y') and tx A B is A(x, y') B(x', y), tn A B followed by the exchange of the copies.
    tn_cmp, xn_cmp, nx_cmp   the compositions of these kernels;  tn_tr, tx_tr  the traces tr A tr B and tr (B ∘ A)
    A1         (W ⊗ U − U ⊗ W) / 2, odd under the exchange of the copies
    corr_id    **tr (W P X R) tr (U P Y R) − tr (U P X R) tr (W P Y R) = 2 (E1 + E2)**, where E1 and E2 are the traces of
               A1 (P ⊗ P) (X ⊗ Y) (R ⊗ R) with P ⊗ P, respectively R ⊗ R, replaced by its antisymmetric part wd P, wd R of ym/WedgeLoss
  With U and Y powers of the step kernel and P, R the free steps between two observables W, X, the left side is the connected
  correlation times the square of the partition function.  An exact identity, kernel level.  Lean 4 core only, no axioms.
-/
import ym.ObsRefl

namespace RepKer

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing HaarGenP HaarGenI SphPos IntPos LinkOut SlabInt SliceKer SliceFlux
open IntCS (lin ev_lin)
open OpPow (evm ecat)
open StepPair (tr_two tr_cyc)
open WedgeLoss (cat4 lnap ip4 Fi fi_val fi_int hf hf_id wd spl)
open ObsRefl (ve_tr ve_sm)

section
variable (S : Nat)

/-- A(x, y) B(x', y') -/
def tn (A B : MP) : MP := mpMul (pk S 4 0 2 A) (pk S 4 1 3 B)
/-- A(x, y') B(x', y) -/
def tx (A B : MP) : MP := mpMul (pk S 4 0 3 A) (pk S 4 1 2 B)

theorem tn_val (A B : MP) (x x' y y' : Cf) (hx : x.length = S) (hx' : x'.length = S) (hy : y.length = S) (hy' : y'.length = S) :
    evC SU2.N (tn S A B) (cat [x ++ x', y ++ y']) = ratR.mul (evC SU2.N A (cat [x, y])) (evC SU2.N B (cat [x', y'])) := by
  have b : Bk S [x, x', y, y'] := b4 hx hx' hy hy'
  have p := pk_val S [x, x', y, y'] 0 2 A b (show 0 < 4 by decide) (show 2 < 4 by decide) hx hy
  have q := pk_val S [x, x', y, y'] 1 3 B b (show 1 < 4 by decide) (show 3 < 4 by decide) hx' hy'
  rw [cat4]
  unfold tn
  rw [evm]
  exact (congrArg (fun a => ratR.mul a _) p).trans (congrArg (ratR.mul _) q)

theorem tx_val (A B : MP) (x x' y y' : Cf) (hx : x.length = S) (hx' : x'.length = S) (hy : y.length = S) (hy' : y'.length = S) :
    evC SU2.N (tx S A B) (cat [x ++ x', y ++ y']) = ratR.mul (evC SU2.N A (cat [x, y'])) (evC SU2.N B (cat [x', y])) := by
  have b : Bk S [x, x', y, y'] := b4 hx hx' hy hy'
  have p := pk_val S [x, x', y, y'] 0 3 A b (show 0 < 4 by decide) (show 3 < 4 by decide) hx hy'
  have q := pk_val S [x, x', y, y'] 1 2 B b (show 1 < 4 by decide) (show 2 < 4 by decide) hx' hy
  rw [cat4]
  unfold tx
  rw [evm]
  exact (congrArg (fun a => ratR.mul a _) p).trans (congrArg (ratR.mul _) q)

/-- the integral over both copies of a product -/
theorem pr2 (P a b : MP) (h : ∀ z z' : Cf, z.length = S → z'.length = S → UC z → UC z' → evC SU2.N P (z ++ z') = ratR.mul (evC SU2.N a z) (evC SU2.N b z')) :
    integN SU2 haarSU2 (S + S) P = ratR.mul (integN SU2 haarSU2 S a) (integN SU2 haarSU2 S b) := by
  refine (ip4 S P a a a a b b b b ratR.one ratR.zero ratR.zero ratR.zero (fun z z' hz hz' uz uz' => ?_)).trans ?_
  · rw [h z z' hz hz' uz uz']
    generalize evC SU2.N a z = u
    generalize evC SU2.N b z' = v
    lib_ring
  · generalize integN SU2 haarSU2 S a = u
    generalize integN SU2 haarSU2 S b = v
    lib_ring

theorem len2 (z z' : Cf) (hz : z.length = S) (hz' : z'.length = S) : (z ++ z').length = S + S := by rw [lnap, hz, hz']

theorem mid (a b c d : Q) : ratR.mul (ratR.mul a b) (ratR.mul c d) = ratR.mul (ratR.mul a c) (ratR.mul b d) := by lib_ring
theorem mid' (a b c d : Q) : ratR.mul (ratR.mul a b) (ratR.mul c d) = ratR.mul (ratR.mul b c) (ratR.mul a d) := by lib_ring

theorem tn_cmp (A B C D : MP) : VE (S + S) (cmp (S + S) (tn S A B) (tn S C D)) (tn S (cmp S A C) (cmp S B D)) := fun p q hp hq up uq => by
  obtain ⟨x, x', e, hx, hx', _, _⟩ := spl S p hp up
  obtain ⟨y, y', e', hy, hy', _, _⟩ := spl S q hq uq
  have k := pr2 S (Fi (S + S) (tn S A B) (tn S C D) p q) (Fi S A C x y) (Fi S B D x' y') (fun z z' hz hz' _ _ => by
    rw [fi_val (S + S) _ _ p q (z ++ z') hp hq (len2 S z z' hz hz'), fi_val S A C x y z hx hy hz, fi_val S B D x' y' z' hx' hy' hz', e, e']
    exact (congr (congrArg _ (tn_val S A B x x' z z' hx hx' hz hz')) (tn_val S C D z z' y y' hz hz' hy hy')).trans (mid _ _ _ _))
  rw [fi_int, fi_int, fi_int] at k
  refine k.trans ?_
  rw [e, e', tn_val S _ _ x x' y y' hx hx' hy hy']

theorem nx_cmp (A B C D : MP) : VE (S + S) (cmp (S + S) (tn S A B) (tx S C D)) (tx S (cmp S A C) (cmp S B D)) := fun p q hp hq up uq => by
  obtain ⟨x, x', e, hx, hx', _, _⟩ := spl S p hp up
  obtain ⟨y, y', e', hy, hy', _, _⟩ := spl S q hq uq
  have k := pr2 S (Fi (S + S) (tn S A B) (tx S C D) p q) (Fi S A C x y') (Fi S B D x' y) (fun z z' hz hz' _ _ => by
    rw [fi_val (S + S) _ _ p q (z ++ z') hp hq (len2 S z z' hz hz'), fi_val S A C x y' z hx hy' hz, fi_val S B D x' y z' hx' hy hz', e, e']
    exact (congr (congrArg _ (tn_val S A B x x' z z' hx hx' hz hz')) (tx_val S C D z z' y y' hz hz' hy hy')).trans (mid _ _ _ _))
  rw [fi_int, fi_int, fi_int] at k
  refine k.trans ?_
  rw [e, e', tx_val S _ _ x x' y y' hx hx' hy hy']

theorem xn_cmp (A B C D : MP) : VE (S + S) (cmp (S + S) (tx S A B) (tn S C D)) (tx S (cmp S A D) (cmp S B C)) := fun p q hp hq up uq => by
  obtain ⟨x, x', e, hx, hx', _, _⟩ := spl S p hp up
  obtain ⟨y, y', e', hy, hy', _, _⟩ := spl S q hq uq
  have k := pr2 S (Fi (S + S) (tx S A B) (tn S C D) p q) (Fi S B C x' y) (Fi S A D x y') (fun z z' hz hz' _ _ => by
    rw [fi_val (S + S) _ _ p q (z ++ z') hp hq (len2 S z z' hz hz'), fi_val S B C x' y z hx' hy hz, fi_val S A D x y' z' hx hy' hz', e, e']
    exact (congr (congrArg _ (tx_val S A B x x' z z' hx hx' hz hz')) (tn_val S C D z z' y y' hz hz' hy hy')).trans (mid' _ _ _ _))
  rw [fi_int, fi_int, fi_int] at k
  refine k.trans ?_
  rw [e, e', tx_val S _ _ x x' y y' hx hx' hy hy']
  exact ratR.mul_comm _ _

/-- **the trace of the product kernel** -/
theorem tn_tr (A B : MP) : tr (S + S) (tn S A B) = ratR.mul (tr S A) (tr S B) :=
  pr2 S (pk (S + S) 1 0 0 (tn S A B)) (pk S 1 0 0 A) (pk S 1 0 0 B) (fun z z' hz hz' _ _ => by
    rw [pk1 (S + S) _ (z ++ z') (len2 S z z' hz hz'), pk1 S A z hz, pk1 S B z' hz']
    exact tn_val S A B z z' z z' hz hz' hz hz')

theorem tx_tr (A B : MP) : tr (S + S) (tx S A B) = tr S (cmp S B A) := by
  rw [tr_two]
  refine int_eq (S + S) _ _ (fun c hc uc => ?_)
  obtain ⟨z, x, e, hz, hx, _, _⟩ := spl S c hc uc
  have p : evC SU2.N (pk S 2 1 0 B) (cat [z, x]) = evC SU2.N B (cat [x, z]) :=
    pk_val S [z, x] 1 0 B (bk_cons hz (bk_cons hx (bk_nil S))) (Nat.lt_succ_self 1) (Nat.succ_pos 1) hx hz
  have v : evC SU2.N (mpMul (pk S 2 1 0 B) A) (z ++ x) = ratR.mul (evC SU2.N B (cat [x, z])) (evC SU2.N A (cat [z, x])) := by
    rw [evm, ecat z x, p]
  rw [pk1 (S + S) _ c hc, e, v]
  exact (tx_val S A B z x z x hz hx hz hx).trans (ratR.mul_comm _ _)

/-! ## the identity -/

variable (W U P X Y R : MP)

/-- the odd part of W ⊗ U -/
def A1 : MP := lin hf (ratR.neg hf) (tn S W U) (tn S U W)

/-- the four factors in one kernel -/
abbrev Nk (W X : MP) : MP := cmp S (cmp S W P) (cmp S X R)

/-- the antisymmetric part of P ⊗ P is used -/
def E1 : Q := tr (S + S) (cmp (S + S) (cmp (S + S) (A1 S W U) (wd S P)) (tn S (cmp S X R) (cmp S Y R)))
/-- the antisymmetric part of R ⊗ R is used -/
def E2 : Q := tr (S + S) (cmp (S + S) (cmp (S + S) (A1 S W U) (tn S (cmp S P X) (cmp S P Y))) (wd S R))

theorem q1 (W U : MP) : tr (S + S) (cmp (S + S) (cmp (S + S) (tn S W U) (tn S P P)) (tn S (cmp S X R) (cmp S Y R))) = ratR.mul (tr S (Nk S P R W X)) (tr S (Nk S P R U Y)) := by
  rw [tr_ext _ _ _ (ve_tr _ _ _ _ (cmp_ext _ _ _ _ _ (tn_cmp S W U P P) (ve_refl _ _)) (tn_cmp S _ _ _ _)), tn_tr]

theorem q2 (W U : MP) : tr (S + S) (cmp (S + S) (cmp (S + S) (tn S W U) (tx S P P)) (tn S (cmp S X R) (cmp S Y R))) = tr S (cmp S (Nk S P R U X) (Nk S P R W Y)) := by
  rw [tr_ext _ _ _ (ve_tr _ _ _ _ (cmp_ext _ _ _ _ _ (nx_cmp S W U P P) (ve_refl _ _)) (xn_cmp S _ _ _ _)), tx_tr]

theorem nk_as (W X : MP) : VE S (cmp S (cmp S W (cmp S P X)) R) (Nk S P R W X) :=
  ve_tr S _ _ _ (cmp_ext S _ _ _ _ (ve_sm S _ _ (assoc S W P X)) (ve_refl S R)) (assoc S (cmp S W P) X R)

theorem q3 (W U : MP) : tr (S + S) (cmp (S + S) (cmp (S + S) (tn S W U) (tn S (cmp S P X) (cmp S P Y))) (tn S R R)) = ratR.mul (tr S (Nk S P R W X)) (tr S (Nk S P R U Y)) := by
  rw [tr_ext _ _ _ (ve_tr _ _ _ _ (cmp_ext _ _ _ _ _ (tn_cmp S W U _ _) (ve_refl _ _)) (tn_cmp S _ _ _ _)), tn_tr, tr_ext S _ _ (nk_as S P R W X), tr_ext S _ _ (nk_as S P R U Y)]

theorem q4 (W U : MP) : tr (S + S) (cmp (S + S) (cmp (S + S) (tn S W U) (tn S (cmp S P X) (cmp S P Y))) (tx S R R)) = tr S (cmp S (Nk S P R U Y) (Nk S P R W X)) := by
  rw [tr_ext _ _ _ (ve_tr _ _ _ _ (cmp_ext _ _ _ _ _ (tn_cmp S W U _ _) (ve_refl _ _)) (nx_cmp S _ _ _ _)), tx_tr, tr_ext S _ _ (cmp_ext S _ _ _ _ (nk_as S P R U Y) (nk_as S P R W X))]

/-- the trace of three factors, the first two being differences -/
theorem tri (d c d' c' : Q) (A A' B B' C : MP) : tr (S + S) (cmp (S + S) (cmp (S + S) (lin d c A A') (lin d' c' B B')) C) =
    ratR.add (ratR.mul d (ratR.add (ratR.mul d' (tr (S + S) (cmp (S + S) (cmp (S + S) A B) C))) (ratR.mul c' (tr (S + S) (cmp (S + S) (cmp (S + S) A B') C)))))
      (ratR.mul c (ratR.add (ratR.mul d' (tr (S + S) (cmp (S + S) (cmp (S + S) A' B) C))) (ratR.mul c' (tr (S + S) (cmp (S + S) (cmp (S + S) A' B') C))))) := by
  have r := ve_refl (S + S)
  have h : ∀ A : MP, tr (S + S) (cmp (S + S) (cmp (S + S) A (lin d' c' B B')) C) =
      ratR.add (ratR.mul d' (tr (S + S) (cmp (S + S) (cmp (S + S) A B) C))) (ratR.mul c' (tr (S + S) (cmp (S + S) (cmp (S + S) A B') C))) := fun A => by
    rw [tr_ext _ _ _ (ve_tr _ _ _ _ (cmp_ext _ _ _ _ _ (cmp_r _ d' c' A B B') (r C)) (cmp_l _ d' c' _ _ C)), SliceFlux.tr_lin]
  rw [tr_ext _ _ _ (ve_tr _ _ _ _ (cmp_ext _ _ _ _ _ (cmp_l _ d c A A' _) (r C)) (cmp_l _ d c _ _ C)), SliceFlux.tr_lin, h, h]

/-- the trace of three factors, the first and the last being differences -/
theorem tri' (d c d' c' : Q) (A A' B C C' : MP) : tr (S + S) (cmp (S + S) (cmp (S + S) (lin d c A A') B) (lin d' c' C C')) =
    ratR.add (ratR.mul d (ratR.add (ratR.mul d' (tr (S + S) (cmp (S + S) (cmp (S + S) A B) C))) (ratR.mul c' (tr (S + S) (cmp (S + S) (cmp (S + S) A B) C')))))
      (ratR.mul c (ratR.add (ratR.mul d' (tr (S + S) (cmp (S + S) (cmp (S + S) A' B) C))) (ratR.mul c' (tr (S + S) (cmp (S + S) (cmp (S + S) A' B) C'))))) := by
  have r := ve_refl (S + S)
  have h : ∀ D : MP, tr (S + S) (cmp (S + S) D (lin d' c' C C')) = ratR.add (ratR.mul d' (tr (S + S) (cmp (S + S) D C))) (ratR.mul c' (tr (S + S) (cmp (S + S) D C'))) := fun D => by
    rw [tr_ext _ _ _ (cmp_r _ d' c' D C C'), SliceFlux.tr_lin]
  rw [tr_ext _ _ _ (ve_tr _ _ _ _ (cmp_ext _ _ _ _ _ (cmp_l _ d c A A' B) (r _)) (cmp_l _ d c _ _ _)), SliceFlux.tr_lin, h, h]

theorem fin (h a b u v : Q) (e : ratR.add h h = ratR.one) :
    ratR.add a (ratR.neg b) = ratR.mul (ratR.add ratR.one ratR.one)
      (ratR.add (ratR.add (ratR.mul h (ratR.add (ratR.mul h a) (ratR.mul (ratR.neg h) u))) (ratR.mul (ratR.neg h) (ratR.add (ratR.mul h b) (ratR.mul (ratR.neg h) v))))
        (ratR.add (ratR.mul h (ratR.add (ratR.mul h a) (ratR.mul (ratR.neg h) v))) (ratR.mul (ratR.neg h) (ratR.add (ratR.mul h b) (ratR.mul (ratR.neg h) u))))) := by
  refine Eq.trans (b := ratR.mul (ratR.mul (ratR.add h h) (ratR.add h h)) (ratR.add a (ratR.neg b))) ?_ ?_
  · rw [e]
    lib_ring
  · lib_ring

/-- **the connected correlation as two traces with an antisymmetric factor** -/
theorem corr_id : ratR.add (ratR.mul (tr S (Nk S P R W X)) (tr S (Nk S P R U Y))) (ratR.neg (ratR.mul (tr S (Nk S P R U X)) (tr S (Nk S P R W Y)))) =
    ratR.mul (ratR.add ratR.one ratR.one) (ratR.add (E1 S W U P X Y R) (E2 S W U P X Y R)) := by
  have e1 : E1 S W U P X Y R = _ := tri S hf (ratR.neg hf) hf (ratR.neg hf) (tn S W U) (tn S U W) (tn S P P) (tx S P P) (tn S (cmp S X R) (cmp S Y R))
  have e2 : E2 S W U P X Y R = _ := tri' S hf (ratR.neg hf) hf (ratR.neg hf) (tn S W U) (tn S U W) (tn S (cmp S P X) (cmp S P Y)) (tn S R R) (tx S R R)
  rw [q1, q2, q1, q2] at e1
  rw [q3, q4, q3, q4, tr_cyc S (Nk S P R U Y), tr_cyc S (Nk S P R W Y)] at e2
  rw [e1, e2]
  exact fin hf _ _ _ _ WedgeLoss.hf2

end

end RepKer

#print axioms RepKer.tn_cmp
#print axioms RepKer.xn_cmp
#print axioms RepKer.tn_tr
#print axioms RepKer.tx_tr
#print axioms RepKer.corr_id
