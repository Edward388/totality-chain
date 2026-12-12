/-
  ns/EnstLocalTimeLe.lean — T37 (goal G859c2-s5q1): ns/EnstLocalTime with the choice ν·Zb = 2Q_0 relaxed to
  2Q_0 ≤ ν·Zb. Any Zb above 2Q_0/ν for which the cutoff choice c₂·Zb ≤ ν² and the time condition n·h·c₁·Zb² ≤ Q_0 hold
  gives, for all t ≤ n, Q_t ≤ 2Q_0 and Z_t ≤ Zb (local_time_le). So one uniform Zb serves every window whose start
  has 2Q ≤ ν·Zb (used to discharge the window energy hypotheses of GlobalCondP).
  Lean 4 core plus ns/EnstLocalTime.
-/
import ns.EnstLocalTime
import ns.H2LargeExplicit

namespace EnstLocalTimeLe
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGlobal EnstGalerkin ForceTwoScale EnstLocal
  EnstLocalGalerkin LatticeSum

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

/-- ν · (S · ν⁻¹) = S. -/
theorem mul_div_cancel (ν S iν : R) (hνi : K.mul ν iν = K.one) : K.mul ν (K.mul S iν) = S :=
  (K.mul_assoc ν S iν).symm.trans ((congrArg (fun x => K.mul x iν) (K.mul_comm ν S)).trans
    ((K.mul_assoc S ν iν).trans ((congrArg (K.mul S) hνi).trans ((K.mul_comm S K.one).trans (K.one_mul S)))))

/-- ν⁻¹ · (ν · Z) = Z. -/
theorem inv_mul_cancel (ν Z iν : R) (hνi : K.mul ν iν = K.one) : K.mul iν (K.mul ν Z) = Z :=
  (K.mul_assoc iν ν Z).symm.trans ((congrArg (fun x => K.mul x Z) ((K.mul_comm iν ν).trans hνi)).trans (K.one_mul Z))

/-- S ≤ ν·Z and ν⁻¹ ≥ 0 give S·ν⁻¹ ≤ Z. -/
theorem div_le (ν S Z iν : R) (hνi : K.mul ν iν = K.one) (hiν : O.nn iν) (hS : Le K O.toCone S (K.mul ν Z)) :
    Le K O.toCone (K.mul S iν) Z := by
  have e := le_mul_nn K O.toCone iν _ _ hiν hS
  cases e with
  | intro d hd => exact ⟨d, hd.1, by rw [K.mul_comm S iν, hd.2, inv_mul_cancel K ν Z iν hνi]⟩

/-- 0 ≤ a ≤ b gives a·a ≤ b·b. -/
theorem sq_le (a b : R) (ha : O.nn a) (hb : O.nn b) (h : Le K O.toCone a b) :
    Le K O.toCone (K.mul a a) (K.mul b b) := by
  have h1 := le_mul_nn K O.toCone a _ _ ha h
  have h2 := le_mul_nn K O.toCone b _ _ hb h
  rw [K.mul_comm b a] at h2
  exact le_trans' K O.toCone _ _ _ h1 h2

include mul_inv h10 in
/-- **Local time with 2Q_0 ≤ ν·Zb.** -/
theorem local_time_le (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (Rc t0 : Nat) (hRM : Rc ≤ M)
    (ι h ν Zb : R) (hh : O.nn h) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (hZb : O.nn Zb)
    (a N : Nat → I → V3 R)
    (hN : ∀ t, Le K O.toCone (lsum K (fun r => dot3 K (N t r) (N t r)) l)
      (lsum K (fun r => dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)) l))
    (hs : ∀ t r, Step K h ν (wt K kz r) (a (t + 1) r) (a t r) (N t r))
    (choice : Le K O.toCone (K.mul (cc K ι (C2 K inv Rc t0)) Zb) (K.mul ν ν))
    (hZ0 : Le K O.toCone (K.add (Q K ν h (Zs K l kz a) (As K l kz a) 0) (Q K ν h (Zs K l kz a) (As K l kz a) 0))
      (K.mul ν Zb))
    (n : Nat) (hn : Le K O.toCone (K.mul (castN K n) (K.mul h (K.mul (cc K ι (C1 K inv Rc)) (K.mul Zb Zb))))
      (Q K ν h (Zs K l kz a) (As K l kz a) 0))
    (t : Nat) (ht : t ≤ n) :
    Le K O.toCone (Q K ν h (Zs K l kz a) (As K l kz a) t)
        (K.add (Q K ν h (Zs K l kz a) (As K l kz a) 0) (Q K ν h (Zs K l kz a) (As K l kz a) 0))
      ∧ Le K O.toCone (Zs K l kz a t) Zb := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have hZ : O.nn (Zs K l kz a 0) :=
    lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (hw r) (dot3_nn K O.toCone _)) l
  have hA : O.nn (As K l kz a 0) :=
    lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (O.nn_sq _) (dot3_nn K O.toCone _)) l
  have hQ : O.nn (Q K ν h (Zs K l kz a) (As K l kz a) 0) :=
    O.nn_add _ _ (O.nn_mul _ _ hν hZ) (O.nn_mul _ _ (O.nn_mul _ _ hh (O.nn_sq ν)) hA)
  have hνi := mul_inv ν hν0
  have hiν : O.nn (inv ν) := H2LargeExplicit.inv_nn K O inv mul_inv ν h10 hν hν0
  have hiv : O.nn (iv K inv (Rc + 1)) := iv_nn K O inv mul_inv h10 Rc
  have two : O.nn (K.add K.one K.one) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  have hc1 : O.nn (cc K ι (C1 K inv Rc)) := O.nn_mul _ _ (O.nn_mul _ _ two (O.nn_sq ι))
    (O.nn_add _ _ (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) (RatModel.nn_one' K O.toCone))
      (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) hiv))
  have hc2 : O.nn (cc K ι (C2 K inv Rc t0)) := O.nn_mul _ _ (O.nn_mul _ _ two (O.nn_sq ι))
    (O.nn_add _ _ (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) (O.nn_sq _))
      (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) hiv))
  have hZb0 : O.nn (K.mul (K.add (Q K ν h (Zs K l kz a) (As K l kz a) 0) (Q K ν h (Zs K l kz a) (As K l kz a) 0)) (inv ν)) :=
    O.nn_mul _ _ (O.nn_add _ _ hQ hQ) hiν
  have hle := div_le K O ν _ Zb (inv ν) hνi hiν hZ0
  have choice0 := le_trans' K O.toCone _ _ _ (le_mul_nn K O.toCone _ _ _ hc2 hle) choice
  have hsq := sq_le K O _ _ hZb0 hZb hle
  have hn0 := le_trans' K O.toCone _ _ _
    (le_mul_nn K O.toCone _ _ _ (RatModel.nn_cast K O.toCone n)
      (le_mul_nn K O.toCone _ _ _ hh (le_mul_nn K O.toCone _ _ _ hc1 hsq))) hn
  have r := EnstLocalTime.local_time K O inv mul_inv h10 l kz hd h1 M hM Rc t0 hRM ι h ν _ hh hν hν0 hZb0 a N hN hs
    choice0 (mul_div_cancel K ν _ (inv ν) hνi) n hn0 t ht
  exact ⟨r.1, le_trans' K O.toCone _ _ _ r.2 hle⟩

end Gen

end EnstLocalTimeLe

#print axioms EnstLocalTimeLe.mul_div_cancel
#print axioms EnstLocalTimeLe.inv_mul_cancel
#print axioms EnstLocalTimeLe.div_le
#print axioms EnstLocalTimeLe.sq_le
#print axioms EnstLocalTimeLe.local_time_le
