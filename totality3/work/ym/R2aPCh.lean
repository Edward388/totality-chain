/-
  ym/R2aPCh — T45, G56e-4b5 [T1] (R2a-6): the PChain conditions of the (R2a) window as τ-polynomials
  (τ = m·u, ζ = (1 − u)·Q·(1 − x) = w·q^{2m}·q, c = q²), their LibRing.E mirrors, and the step to PChainS:
      uM_eq    u·M(m, ζ, c)                 = phi(PM0, PL, 0, τ)
      uuN_eq   u²·N(m, ζ, c)                = phi(PN0, PN1, PL, τ)
      alt_eq   u²·(u·M) + x·(u²·N)          = phi(A0, A1, A2, τ)
      cond     PL ≥ 0, phi(PM0, PL, 0, τ) ≥ 0, phi(A0, A1, A2, τ) ≥ 0, u ≤ 2x(σ + 1)
               ⇒ L ≥ 0,  M ≥ 0,  σ·2M + (2M + N) ≥ 0
      dcond    3 ≤ m·u, 0 ≤ u  ⇒  Ld, Md, σ·2Md + (2Md + Nd) ≥ 0 at w = 1 − u
  Lean 4 core only, no axioms.
-/
import ym.R2aMir
import ym.R2aSig
import ym.PConvK
import ym.RingZ

namespace R2aPCh

open YMChain LinkIntegral SU2Char LibRing

variable {R : Type} (K : DetChain.CRing R)

def zz (u x Q : R) : R := K.mul (K.mul (K.add K.one (K.neg u)) Q) (K.add K.one (K.neg x))
def cc (x : R) : R := K.mul (K.add K.one (K.neg x)) (K.add K.one (K.neg x))
def PL (u x Q : R) : R := PConvK.Lq K (zz K u x Q) (cc K x)
def PM0 (u x Q : R) : R :=
  K.mul u (K.add (K.neg (K.add (zz K u x Q) (zz K u x Q))) (K.mul (cN K 2) (K.mul (cc K x) (K.mul (zz K u x Q) (zz K u x Q)))))
def PN0 (u x Q : R) : R :=
  K.add (K.neg (K.mul (cN K 2) (K.mul (K.mul u u) (zz K u x Q))))
    (K.mul (cN K 4) (K.mul (K.mul u u) (K.mul (cc K x) (K.mul (zz K u x Q) (zz K u x Q)))))
def PN1 (u x Q : R) : R :=
  K.add (K.neg (K.mul (cN K 4) (K.mul u (zz K u x Q))))
    (K.mul (cN K 4) (K.mul u (K.mul (cc K x) (K.mul (zz K u x Q) (zz K u x Q)))))
def A0 (u x Q : R) : R := K.add (K.mul (K.mul u u) (PM0 K u x Q)) (K.mul x (PN0 K u x Q))
def A1 (u x Q : R) : R := K.add (K.mul (K.mul u u) (PL K u x Q)) (K.mul x (PN1 K u x Q))
def A2 (u x Q : R) : R := K.mul x (PL K u x Q)

def zzE (u x Q : E) : E := .mul (.mul (.add .one (.neg u)) Q) (.add .one (.neg x))
def ccE (x : E) : E := .mul (.add .one (.neg x)) (.add .one (.neg x))
def PLE (u x Q : E) : E := .add (.add .one (.neg (.add (zzE u x Q) (zzE u x Q)))) (.mul (ccE x) (.mul (zzE u x Q) (zzE u x Q)))
def PM0E (u x Q : E) : E :=
  .mul u (.add (.neg (.add (zzE u x Q) (zzE u x Q))) (.mul (.const 2) (.mul (ccE x) (.mul (zzE u x Q) (zzE u x Q)))))
def PN0E (u x Q : E) : E :=
  .add (.neg (.mul (.const 2) (.mul (.mul u u) (zzE u x Q))))
    (.mul (.const 4) (.mul (.mul u u) (.mul (ccE x) (.mul (zzE u x Q) (zzE u x Q)))))
def PN1E (u x Q : E) : E :=
  .add (.neg (.mul (.const 4) (.mul u (zzE u x Q))))
    (.mul (.const 4) (.mul u (.mul (ccE x) (.mul (zzE u x Q) (zzE u x Q)))))
def A0E (u x Q : E) : E := .add (.mul (.mul u u) (PM0E u x Q)) (.mul x (PN0E u x Q))
def A1E (u x Q : E) : E := .add (.mul (.mul u u) (PLE u x Q)) (.mul x (PN1E u x Q))
def A2E (u x Q : E) : E := .mul x (PLE u x Q)

theorem eval_PLE (ρ : Nat → R) (u x Q : E) : eval K ρ (PLE u x Q) = PL K (eval K ρ u) (eval K ρ x) (eval K ρ Q) := rfl
theorem eval_PM0E (ρ : Nat → R) (u x Q : E) : eval K ρ (PM0E u x Q) = PM0 K (eval K ρ u) (eval K ρ x) (eval K ρ Q) := rfl
theorem eval_A0E (ρ : Nat → R) (u x Q : E) : eval K ρ (A0E u x Q) = A0 K (eval K ρ u) (eval K ρ x) (eval K ρ Q) := rfl
theorem eval_A1E (ρ : Nat → R) (u x Q : E) : eval K ρ (A1E u x Q) = A1 K (eval K ρ u) (eval K ρ x) (eval K ρ Q) := rfl
theorem eval_A2E (ρ : Nat → R) (u x Q : E) : eval K ρ (A2E u x Q) = A2 K (eval K ρ u) (eval K ρ x) (eval K ρ Q) := rfl

theorem uM_eq (u x Q : R) (m : Nat) :
    K.mul u (PConvK.Mq K m (zz K u x Q) (cc K x)) = R2aTau.phi K (PM0 K u x Q) (PL K u x Q) K.zero (K.mul (cN K m) u) := by
  unfold PConvK.Mq R2aTau.phi PM0 PL PConvK.Lq
  rw [SU2Char.cN_add K (m + 1) 1, SU2Char.cN_add K m 1]
  generalize cN K m = a
  generalize zz K u x Q = z
  generalize cc K x = c
  unfold SU2Char.cN
  ring_z

theorem uuN_eq (u x Q : R) (m : Nat) :
    K.mul (K.mul u u) (PConvK.Nq K m (zz K u x Q) (cc K x))
      = R2aTau.phi K (PN0 K u x Q) (PN1 K u x Q) (PL K u x Q) (K.mul (cN K m) u) := by
  unfold PConvK.Nq R2aTau.phi PN0 PN1 PL PConvK.Lq
  rw [SU2Char.cN_add K (m + 1) 1, SU2Char.cN_add K m 1]
  generalize cN K m = a
  generalize zz K u x Q = z
  generalize cc K x = c
  unfold SU2Char.cN
  ring_z

theorem alt_eq (u x Q : R) (m : Nat) :
    K.add (K.mul (K.mul u u) (K.mul u (PConvK.Mq K m (zz K u x Q) (cc K x))))
        (K.mul x (K.mul (K.mul u u) (PConvK.Nq K m (zz K u x Q) (cc K x))))
      = R2aTau.phi K (A0 K u x Q) (A1 K u x Q) (A2 K u x Q) (K.mul (cN K m) u) := by
  rw [uM_eq, uuN_eq]
  unfold R2aTau.phi A0 A1 A2
  generalize PM0 K u x Q = p0
  generalize PN0 K u x Q = n0
  generalize PN1 K u x Q = n1
  generalize PL K u x Q = l
  generalize K.mul (cN K m) u = t
  lib_ring

variable (O : ORing K)

theorem cond (σ m : Nat) (u x Q : R) (hu : YMChain.Pos K O u) (hx : YMChain.Pos K O x)
    (hs : O.le u (K.mul (K.add x x) (K.add (cN K σ) K.one)))
    (hL : O.le K.zero (PL K u x Q))
    (hM : O.le K.zero (R2aTau.phi K (PM0 K u x Q) (PL K u x Q) K.zero (K.mul (cN K m) u)))
    (hA : O.le K.zero (R2aTau.phi K (A0 K u x Q) (A1 K u x Q) (A2 K u x Q) (K.mul (cN K m) u))) :
    O.le K.zero (PConvK.Lq K (zz K u x Q) (cc K x)) ∧ O.le K.zero (PConvK.Mq K m (zz K u x Q) (cc K x)) ∧
    O.le K.zero (K.add (K.mul (cN K σ) (K.add (PConvK.Mq K m (zz K u x Q) (cc K x)) (PConvK.Mq K m (zz K u x Q) (cc K x))))
      (K.add (K.add (PConvK.Mq K m (zz K u x Q) (cc K x)) (PConvK.Mq K m (zz K u x Q) (cc K x)))
        (PConvK.Nq K m (zz K u x Q) (cc K x)))) := by
  rw [← uM_eq] at hM
  rw [← alt_eq] at hA
  have hM' := B2Box.nn_cancel K O _ _ hu hM
  exact ⟨hL, hM', R2aSig.sig K O _ _ _ u x hM' hx hu hs hA⟩

/-- the w-conditions at w = 1 − u from 3 ≤ m·u -/
theorem dcond (h1 : O.le K.zero K.one) (σ m : Nat) (u : R) (hu0 : O.le K.zero u)
    (ht3 : O.le (cN K 3) (K.mul (cN K m) u)) :
    O.le K.zero (PConvK.Ld K (K.add K.one (K.neg u))) ∧ O.le K.zero (PConvK.Md K m (K.add K.one (K.neg u))) ∧
    O.le K.zero (K.add (K.mul (cN K σ) (K.add (PConvK.Md K m (K.add K.one (K.neg u))) (PConvK.Md K m (K.add K.one (K.neg u)))))
      (K.add (K.add (PConvK.Md K m (K.add K.one (K.neg u))) (PConvK.Md K m (K.add K.one (K.neg u))))
        (PConvK.Nd K m (K.add K.one (K.neg u))))) := by
  have ha0 := BDom.cnn K O h1 m
  have g3 : O.le K.zero (K.add (K.mul (cN K m) u) (K.neg (cN K 3))) := BDom.subNN K O _ _ ht3
  have g3' : O.le K.zero (K.add (K.mul (K.add (cN K m) K.one) u) (K.neg (cN K 3))) :=
    O.le_trans _ _ _ (HeatGoodL.add_nn K O _ _ g3 hu0) (N0Close.le_eq K O _ _ (by lib_ring))
  have hMd : O.le K.zero (PConvK.Md K m (K.add K.one (K.neg u))) := by
    have s := HeatGoodL.add_nn K O _ _ g3 (HeatGoodL.add_nn K O _ _ (BDom.cnn K O h1 2) hu0)
    refine O.le_trans _ _ _ s (N0Close.le_eq K O _ _ ?_)
    unfold PConvK.Md
    rw [SU2Char.cN_add K m 1]
    generalize cN K m = a
    unfold SU2Char.cN
    ring_z
  have hS : O.le K.zero (K.add (K.add (PConvK.Md K m (K.add K.one (K.neg u))) (PConvK.Md K m (K.add K.one (K.neg u))))
      (PConvK.Nd K m (K.add K.one (K.neg u)))) := by
    have s1 := O.mul_nonneg _ _ (HeatGoodL.add_nn K O _ _ ha0 h1) g3'
    have s2 := O.mul_nonneg _ _ (BDom.cnn K O h1 2) (O.mul_nonneg _ _ ha0 hu0)
    have s3 := O.mul_nonneg _ _ (BDom.cnn K O h1 2) hu0
    have s := HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ s1 s2) s3) ha0
    refine O.le_trans _ _ _ s (N0Close.le_eq K O _ _ ?_)
    unfold PConvK.Md PConvK.Nd
    rw [SU2Char.cN_add K m 1]
    generalize cN K m = a
    unfold SU2Char.cN
    ring_z
  refine ⟨?_, hMd, HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ (BDom.cnn K O h1 σ) (HeatGoodL.add_nn K O _ _ hMd hMd)) hS⟩
  unfold PConvK.Ld
  exact O.le_trans _ _ _ hu0 (N0Close.le_eq K O _ _ (by lib_ring))

end R2aPCh

#print axioms R2aPCh.eval_PLE
#print axioms R2aPCh.eval_PM0E
#print axioms R2aPCh.eval_A0E
#print axioms R2aPCh.eval_A1E
#print axioms R2aPCh.eval_A2E
#print axioms R2aPCh.uM_eq
#print axioms R2aPCh.uuN_eq
#print axioms R2aPCh.alt_eq
#print axioms R2aPCh.cond
#print axioms R2aPCh.dcond
