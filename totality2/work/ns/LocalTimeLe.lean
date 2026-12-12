/-
  ns/LocalTimeLe.lean — T37 (goal G795b-h, piece a): the large-data local bound with the enstrophy level as an upper
  bound instead of an equation, and restarted at any window start. With cutoffs c₂Zb ≤ ν² (as in
  EnstLocalTime.local_time) and the budget Q_0 + n·h·c₁Zb² ≤ ν·Zb (no equation νZb = 2Q_0 needed):
    local_time_le   Z_t ≤ Zb for every t ≤ n,
    window_z        if Q(n·k) ≤ Qmax and Qmax + n·h·c₁Zb² ≤ ν·Zb, then Z_{n·k+t} ≤ Zb for every t ≤ n.
  So one bound Qmax on Q at the window starts fixes one Zb for every window (the hZA hypothesis of
  WindowShift.large_chain).

  Lean 4 core plus ns/EnstLocalGalerkin.
-/
import ns.EnstLocalGalerkin

namespace LocalTimeLe
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGlobal EnstGalerkin ForceTwoScale EnstLocal
  EnstLocalGalerkin LatticeSum

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
/-- **Z_t ≤ Zb on t ≤ n from the budget Q_0 + n h c₁ Zb² ≤ ν Zb** -/
theorem local_time_le (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (Rc t0 : Nat) (hRM : Rc ≤ M)
    (ι h ν Zb : R) (hh : O.nn h) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (hZb : O.nn Zb)
    (a N : Nat → I → V3 R)
    (hN : ∀ t, Le K O.toCone (lsum K (fun r => dot3 K (N t r) (N t r)) l)
      (lsum K (fun r => dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)) l))
    (hs : ∀ t r, Step K h ν (wt K kz r) (a (t + 1) r) (a t r) (N t r))
    (choice : Le K O.toCone (K.mul (cc K ι (C2 K inv Rc t0)) Zb) (K.mul ν ν))
    (n : Nat) (budget : Le K O.toCone (K.add (Q K ν h (Zs K l kz a) (As K l kz a) 0)
      (K.mul (castN K n) (K.mul h (K.mul (cc K ι (C1 K inv Rc)) (K.mul Zb Zb))))) (K.mul ν Zb))
    (t : Nat) (ht : t ≤ n) : Le K O.toCone (Zs K l kz a t) Zb := by
  have q := local_galerkin K O inv mul_inv h10 l kz hd h1 M hM Rc t0 hRM ι h ν Zb hh hν hν0 hZb a N hN hs choice n
    budget t ht
  have hD : O.nn (K.mul h (K.mul (cc K ι (C1 K inv Rc)) (K.mul Zb Zb))) := by
    have hiv : O.nn (iv K inv (Rc + 1)) := iv_nn K O inv mul_inv h10 Rc
    have two : O.nn (K.add K.one K.one) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
    exact O.nn_mul _ _ hh (O.nn_mul _ _ (O.nn_mul _ _ (O.nn_mul _ _ two (O.nn_sq ι))
      (O.nn_add _ _ (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) (RatModel.nn_one' K O.toCone))
        (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) hiv))) (O.nn_sq Zb))
  have tn := ForceSob.le_mul_right' K O.toCone (RatModel.cast_mono K O.toCone t n ht) hD
  have q2 := le_trans' K O.toCone _ _ _ q (le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone _) tn)
  have q3 := le_trans' K O.toCone _ _ _ q2 budget
  have hA : O.nn (As K l kz a t) :=
    lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (O.nn_sq _) (dot3_nn K O.toCone _)) l
  have hz : Le K O.toCone (K.mul ν (Zs K l kz a t)) (Q K ν h (Zs K l kz a) (As K l kz a) t) :=
    ⟨K.mul (K.mul h (K.mul ν ν)) (As K l kz a t), O.nn_mul _ _ (O.nn_mul _ _ hh (O.nn_sq ν)) hA, rfl⟩
  exact le_of_mul_le K O ν _ _ hν hν0 (le_trans' K O.toCone _ _ _ hz q3)

include mul_inv h10 in
/-- **one Qmax at the window starts gives one Zb on every window** -/
theorem window_z (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (Rc t0 : Nat) (hRM : Rc ≤ M)
    (ι h ν Zb : R) (hh : O.nn h) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (hZb : O.nn Zb)
    (a N : Nat → I → V3 R)
    (hN : ∀ t, Le K O.toCone (lsum K (fun r => dot3 K (N t r) (N t r)) l)
      (lsum K (fun r => dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)) l))
    (hs : ∀ t r, Step K h ν (wt K kz r) (a (t + 1) r) (a t r) (N t r))
    (choice : Le K O.toCone (K.mul (cc K ι (C2 K inv Rc t0)) Zb) (K.mul ν ν))
    (n k : Nat) (Qmax : R) (hQ : Le K O.toCone (Q K ν h (Zs K l kz a) (As K l kz a) (n * k)) Qmax)
    (hbud : Le K O.toCone (K.add Qmax (K.mul (castN K n) (K.mul h (K.mul (cc K ι (C1 K inv Rc)) (K.mul Zb Zb)))))
      (K.mul ν Zb))
    (t : Nat) (ht : t ≤ n) : Le K O.toCone (Zs K l kz a (n * k + t)) Zb :=
  local_time_le K O inv mul_inv h10 l kz hd h1 M hM Rc t0 hRM ι h ν Zb hh hν hν0 hZb
    (fun s => a (n * k + s)) (fun s => N (n * k + s)) (fun s => hN (n * k + s)) (fun s r => hs (n * k + s) r) choice n
    (le_trans' K O.toCone _ _ _ (le_add' K O.toCone _ _ _ _ hQ (le_refl' K O.toCone _)) hbud) t ht

end Gen

end LocalTimeLe

#print axioms LocalTimeLe.local_time_le
#print axioms LocalTimeLe.window_z
