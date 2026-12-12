/-
  lang/ScalarQ — the scalar ℓ in the layer ℤ[y]/(G) (LGL P2d-0, T4, Tr23f-3g, K7c, MG8-e1: the ring facts that
  lang/IntClosedA assumes). For G = g ++ [1] and ℓ = l′ + 2, in R = ℤ[y]/(G) (lang/PolQuotZ):
      ι(ℓ) x = 0  ⇒  x = 0                    (ℓ is not a zero divisor: multiplying a reduced polynomial by ℓ keeps
                                                it reduced, and ℓ c = 0 ⇒ c = 0 in ℤ)                    (l_nzd)
      1 = ι(ℓ) a  is impossible when deg G ≥ 1  (compare constant coefficients: 1 = ℓ c has no solution)  (one_not)
    int_cancel, int_one_ne, len_red, mul_iota, l_nzd, one_not
  Lean 4 core plus lang/RootSeqLayer; proofs by hand, no axioms.
-/
import lang.RootSeqLayer

namespace ScalarQ

open DetChain LibRing
open LibInt (intR)
open Found.Mot57 (coef Ext trim)
open Found.Mot58 (scal coef_scal)
open Found.Mot60 (ZTest PolT mk polRing mk_val mk_eq ext_mk)
open HenselDeg (mk_scal len_scal)
open PolQuotZ (QT qRing qred red red_len red_short qval_inj)
open AdjRootZ (iota qred_mul)
open LocDich (intZT)

/-- ℓ c = 0 ⇒ c = 0 for ℓ = l′ + 2. -/
theorem int_cancel (l' : Nat) : ∀ c : Int, Int.ofNat (l' + 2) * c = 0 → c = 0
  | Int.ofNat 0, _ => rfl
  | Int.ofNat (n + 1), h => by
    have h2 : (l' + 2) * (n + 1) = 0 := Int.ofNat.inj h
    exact Nat.noConfusion h2
  | Int.negSucc _, h => Int.noConfusion h

/-- 1 = ℓ c is impossible for ℓ = l′ + 2. -/
theorem int_one_ne (l' : Nat) : ∀ c : Int, 1 = Int.ofNat (l' + 2) * c → False
  | Int.ofNat 0, h => by
    have h2 : 1 = (l' + 2) * 0 := Int.ofNat.inj h
    exact Nat.noConfusion h2
  | Int.ofNat (n + 1), h => by
    have h2 : 1 = (l' + 2) * (n + 1) := Int.ofNat.inj h
    have h3 : 0 = (l' + 2) * n + l' + 1 := Nat.succ.inj h2
    exact Nat.noConfusion h3
  | Int.negSucc _, h => Int.noConfusion h

theorem len_red (g : List Int) (x : QT intR intZT g) : x.1.1.length ≤ g.length := by
  rw [← x.2]
  exact red_len intR intZT g x.1

/-- ι(c) x is the class of c · x. -/
theorem mul_iota (g : List Int) (c : Int) (x : QT intR intZT g) :
    (qRing intR intZT g).mul ((iota intR intZT g).f c) x = qred intR intZT g (mk intR intZT (scal intR c x.1.1)) := by
  exact ((congrArg (qred intR intZT g) ((mk_scal intR intZT c x.1.1).trans
    (congrArg (fun p => (polRing intR intZT).mul (mk intR intZT [c]) p) (mk_val intR intZT x.1)))).trans
    ((qred_mul intR intZT g _ _).trans
      (congrArg (fun q => (qRing intR intZT g).mul (qred intR intZT g (mk intR intZT [c])) q)
        (RootSeqLayer.qred_val g x)))).symm

theorem red_scal (g : List Int) (c : Int) (x : QT intR intZT g) :
    red intR intZT g (mk intR intZT (scal intR c x.1.1)) = mk intR intZT (scal intR c x.1.1) :=
  red_short intR intZT g _ (Nat.le_trans (PolQuot.len_trim _ _)
    (Nat.le_trans (Nat.le_of_eq (len_scal intR c x.1.1)) (len_red g x)))

/-- **ℓ is not a zero divisor in ℤ[y]/(G).** -/
theorem l_nzd (g : List Int) (l' : Nat) (x : QT intR intZT g)
    (h : (qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (l' + 2))) x = (qRing intR intZT g).zero) :
    x = (qRing intR intZT g).zero := by
  rw [mul_iota] at h
  have h1 : mk intR intZT (scal intR (Int.ofNat (l' + 2)) x.1.1) = (polRing intR intZT).zero := by
    have e := congrArg Subtype.val h
    rw [show (qred intR intZT g (mk intR intZT (scal intR (Int.ofNat (l' + 2)) x.1.1))).1
      = red intR intZT g (mk intR intZT (scal intR (Int.ofNat (l' + 2)) x.1.1)) from rfl, red_scal] at e
    exact e.trans (red_short intR intZT g _ (Nat.zero_le _))
  have hE : Ext intR x.1.1 [] := fun i => by
    have e := ext_mk intR intZT (scal intR (Int.ofNat (l' + 2)) x.1.1) i
    rw [h1, coef_scal] at e
    exact int_cancel l' _ e.symm
  have h2 : x.1 = (polRing intR intZT).zero := (mk_val intR intZT x.1).symm.trans (mk_eq intR intZT _ _ hE)
  apply qval_inj
  rw [h2]
  exact (red_short intR intZT g _ (Nat.zero_le _)).symm

/-- **1 is not a multiple of ℓ in ℤ[y]/(G) when deg G ≥ 1.** -/
theorem one_not (g0 : Int) (gs : List Int) (l' : Nat) (a : QT intR intZT (g0 :: gs))
    (h : (qRing intR intZT (g0 :: gs)).one
      = (qRing intR intZT (g0 :: gs)).mul ((iota intR intZT (g0 :: gs)).f (Int.ofNat (l' + 2))) a) : False := by
  rw [mul_iota] at h
  have e := congrArg Subtype.val h
  rw [show (qred intR intZT (g0 :: gs) (mk intR intZT (scal intR (Int.ofNat (l' + 2)) a.1.1))).1
    = red intR intZT (g0 :: gs) (mk intR intZT (scal intR (Int.ofNat (l' + 2)) a.1.1)) from rfl, red_scal] at e
  have e1 : red intR intZT (g0 :: gs) (polRing intR intZT).one = (polRing intR intZT).one :=
    red_short intR intZT (g0 :: gs) _ (Nat.le_trans (PolQuot.len_trim _ _) (Nat.succ_le_succ (Nat.zero_le _)))
  have e2 : (polRing intR intZT).one = mk intR intZT (scal intR (Int.ofNat (l' + 2)) a.1.1) := e1.symm.trans e
  have e3 := ext_mk intR intZT [intR.one] 0
  have e4 := ext_mk intR intZT (scal intR (Int.ofNat (l' + 2)) a.1.1) 0
  rw [coef_scal] at e4
  have e5 : coef intR (mk intR intZT [intR.one]).1 0 = coef intR (mk intR intZT (scal intR (Int.ofNat (l' + 2)) a.1.1)).1 0 :=
    congrArg (fun p : PolT intR intZT => coef intR p.1 0) e2
  exact int_one_ne l' _ ((e3.symm.trans e5).trans e4)

end ScalarQ

#print axioms ScalarQ.int_cancel
#print axioms ScalarQ.int_one_ne
#print axioms ScalarQ.len_red
#print axioms ScalarQ.mul_iota
#print axioms ScalarQ.red_scal
#print axioms ScalarQ.l_nzd
#print axioms ScalarQ.one_not
