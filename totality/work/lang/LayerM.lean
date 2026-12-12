/-
  lang/LayerM — a decidable test for the ideal (ℓ, φ(θ)) of the layer ℤ[y]/(G) (LGL P2d-0, T4, Tr23f-3g, K7c,
  MG8-e2: the test inM of lang/IntClosedA). For ℓ = m + 2 and a monic φ = p ++ [1]:
      inM z = true  iff  every coefficient of the remainder r of z (as a reduced polynomial) modulo φ is ≡ 0 (mod ℓ)
  and then z = ι(ℓ) a + φ(θ) b in ℤ[y]/(G) (in_ideal): z = q φ + r with r = ℓ w coefficientwise (all_lift).
    tdiv, allT, inM, beq0, and_l, and_r, cg2, all_lift, in_ideal
  Lean 4 core plus lang/ScalarQ, lang/RedZl; proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.ScalarQ
import lang.RedZl
import lib.RingTac
import lib.IntRing

namespace LayerM

open DetChain LibRing
open LibInt (intR)
open Found.Mot57 (coef Ext)
open Found.Mot58 (addR scal mulR coef_add)
open Found.Mot60 (ZTest PolT mk polRing mk_val mk_eq)
open HenselDeg (mk_add mk_mul mk_scal)
open PolQuotZ (QT qRing qred)
open AdjRootZ (iota qred_add qred_mul)
open LocDich (intZT)

/-- c ≡ 0 (mod ℓ), ℓ = m + 2. -/
def tdiv (m : Nat) (c : Int) : Bool := Nat.beq (IrrEx.redI m c) 0

/-- every entry ≡ 0 (mod ℓ). -/
def allT (m : Nat) : List Int → Bool
  | [] => true
  | c :: r => tdiv m c && allT m r

/-- the test for (ℓ, φ(θ)), φ = p ++ [1]. -/
def inM (m : Nat) (g p : List Int) (z : QT intR intZT g) : Bool := allT m (MonicDiv.divM intR p z.1.1).2

theorem beq0 : ∀ n : Nat, Nat.beq n 0 = true → n = 0
  | 0, _ => rfl
  | _ + 1, h => Bool.noConfusion h

theorem and_l : ∀ a b : Bool, (a && b) = true → a = true
  | true, _, _ => rfl
  | false, _, h => h

theorem and_r : ∀ a b : Bool, (a && b) = true → b = true
  | true, _, h => h
  | false, _, h => Bool.noConfusion h

/-- equal arguments give equal values of a binary operation. -/
theorem cg2 {A : Type} (f : A → A → A) {a b c d : A} (h1 : a = b) (h2 : c = d) : f a c = f b d := by
  rw [h1, h2]

/-- entries ≡ 0 (mod ℓ) form ℓ times a list. -/
theorem all_lift (m : Nat) : ∀ r : List Int, allT m r = true →
    Exists fun w : List Int => Ext intR r (scal intR (Int.ofNat (m + 1 + 1)) w)
  | [], _ => ⟨[], fun _ => rfl⟩
  | c :: r, h => by
    obtain ⟨w, hw⟩ := all_lift m r (and_r _ _ h)
    obtain ⟨t, ht⟩ := RedZl.rs m c
    have h0 : IrrEx.redI m c = 0 := beq0 _ (and_l _ _ h)
    have hc : c = Int.ofNat (m + 1 + 1) * t :=
      calc c = Int.ofNat (IrrEx.redI m c) + Int.ofNat (m + 1 + 1) * t := ht
        _ = 0 + Int.ofNat (m + 1 + 1) * t := congrArg (fun x => Int.ofNat x + Int.ofNat (m + 1 + 1) * t) h0
        _ = Int.ofNat (m + 1 + 1) * t := by lib_int
    exact ⟨t :: w, fun i => match i with
      | 0 => hc
      | i + 1 => hw i⟩

/-- **an element passing the test lies in (ℓ, φ(θ)).** -/
theorem in_ideal (m : Nat) (g p : List Int) (z : QT intR intZT g) (h : inM m g p z = true) :
    Exists fun a : QT intR intZT g => Exists fun b : QT intR intZT g =>
      z = (qRing intR intZT g).add ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (m + 1 + 1))) a)
        ((qRing intR intZT g).mul (qred intR intZT g (mk intR intZT (p ++ [intR.one]))) b) := by
  obtain ⟨w, hw⟩ := all_lift m _ h
  have hz := MonicDiv.divM_ext intR p z.1.1
  have hE : Ext intR z.1.1 (addR intR (mulR intR (MonicDiv.divM intR p z.1.1).1 (p ++ [intR.one]))
      (scal intR (Int.ofNat (m + 1 + 1)) w)) := fun i => by
    rw [hz i, coef_add, coef_add, hw i]
  have hm : z.1 = (polRing intR intZT).add
      ((polRing intR intZT).mul (mk intR intZT (MonicDiv.divM intR p z.1.1).1) (mk intR intZT (p ++ [intR.one])))
      ((polRing intR intZT).mul (mk intR intZT [Int.ofNat (m + 1 + 1)]) (mk intR intZT w)) := by
    rw [← mk_mul intR intZT (MonicDiv.divM intR p z.1.1).1 (p ++ [intR.one]),
      ← mk_scal intR intZT (Int.ofNat (m + 1 + 1)) w, ← mk_add intR intZT _ _]
    exact (mk_val intR intZT z.1).symm.trans (mk_eq intR intZT _ _ hE)
  refine ⟨qred intR intZT g (mk intR intZT w), qred intR intZT g (mk intR intZT (MonicDiv.divM intR p z.1.1).1), ?_⟩
  have hq : z = (qRing intR intZT g).add
      ((qRing intR intZT g).mul (qred intR intZT g (mk intR intZT (MonicDiv.divM intR p z.1.1).1))
        (qred intR intZT g (mk intR intZT (p ++ [intR.one]))))
      ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (m + 1 + 1))) (qred intR intZT g (mk intR intZT w))) :=
    (RootSeqLayer.qred_val g z).symm.trans ((congrArg (qred intR intZT g) hm).trans
      ((qred_add intR intZT g _ _).trans (cg2 (qRing intR intZT g).add (qred_mul intR intZT g _ _)
        (qred_mul intR intZT g _ _))))
  exact hq.trans (by lib_ring)

end LayerM

#print axioms LayerM.tdiv
#print axioms LayerM.allT
#print axioms LayerM.inM
#print axioms LayerM.beq0
#print axioms LayerM.and_l
#print axioms LayerM.and_r
#print axioms LayerM.cg2
#print axioms LayerM.all_lift
#print axioms LayerM.in_ideal
