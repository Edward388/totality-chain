/-
  ns/EnstLocalTime.lean — T37 cycle 1027 (goal G675): the large-data local bound in closed form. With Zb chosen so
  that ν·Zb = 2Q_0 and cutoffs with c₂Zb ≤ ν² (ChooseCutoff), every step count n with n·h·c₁·Zb² ≤ Q_0 gives, for
  all t ≤ n,
    Q_t ≤ 2 Q_0     and     Z_t ≤ Zb = 2Q_0/ν,
  i.e. the enstrophy at most doubles (relative to Q_0/ν) on the time interval n·h ≤ Q_0/(c₁ Zb²) = ν²/(4 c₁ Q_0),
  which depends only on Q_0, ν and the cutoffs — not on the truncation (local_time).

  Lean 4 core plus ns/EnstLocalGalerkin, ns/EnstGlobal (le_of_mul_le).
-/
import ns.EnstLocalGalerkin

namespace EnstLocalTime
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGlobal EnstGalerkin ForceTwoScale EnstLocal
  EnstLocalGalerkin LatticeSum

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
theorem local_time (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (Rc t0 : Nat) (hRM : Rc ≤ M)
    (ι h ν Zb : R) (hh : O.nn h) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (hZb : O.nn Zb)
    (a N : Nat → I → V3 R)
    (hN : ∀ t, Le K O.toCone (lsum K (fun r => dot3 K (N t r) (N t r)) l)
      (lsum K (fun r => dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)) l))
    (hs : ∀ t r, Step K h ν (wt K kz r) (a (t + 1) r) (a t r) (N t r))
    (choice : Le K O.toCone (K.mul (cc K ι (C2 K inv Rc t0)) Zb) (K.mul ν ν))
    (hZ0 : K.mul ν Zb = K.add (Q K ν h (Zs K l kz a) (As K l kz a) 0) (Q K ν h (Zs K l kz a) (As K l kz a) 0))
    (n : Nat) (hn : Le K O.toCone (K.mul (castN K n) (K.mul h (K.mul (cc K ι (C1 K inv Rc)) (K.mul Zb Zb))))
      (Q K ν h (Zs K l kz a) (As K l kz a) 0))
    (t : Nat) (ht : t ≤ n) :
    Le K O.toCone (Q K ν h (Zs K l kz a) (As K l kz a) t)
        (K.add (Q K ν h (Zs K l kz a) (As K l kz a) 0) (Q K ν h (Zs K l kz a) (As K l kz a) 0))
      ∧ Le K O.toCone (Zs K l kz a t) Zb := by
  have budget : Le K O.toCone (K.add (Q K ν h (Zs K l kz a) (As K l kz a) 0)
      (K.mul (castN K n) (K.mul h (K.mul (cc K ι (C1 K inv Rc)) (K.mul Zb Zb))))) (K.mul ν Zb) := by
    rw [hZ0]; exact le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone _) hn
  have q := local_galerkin K O inv mul_inv h10 l kz hd h1 M hM Rc t0 hRM ι h ν Zb hh hν hν0 hZb a N hN hs choice n
    budget t ht
  have hD : O.nn (K.mul h (K.mul (cc K ι (C1 K inv Rc)) (K.mul Zb Zb))) := by
    have hiv : O.nn (iv K inv (Rc + 1)) := iv_nn K O inv mul_inv h10 Rc
    have two : O.nn (K.add K.one K.one) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
    exact O.nn_mul _ _ hh (O.nn_mul _ _ (O.nn_mul _ _ (O.nn_mul _ _ two (O.nn_sq ι))
      (O.nn_add _ _ (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) (RatModel.nn_one' K O.toCone))
        (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) hiv))) (O.nn_sq Zb))
  have tn := ForceSob.le_mul_right' K O.toCone (RatModel.cast_mono K O.toCone t n ht) hD
  have q2 := le_trans' K O.toCone _ _ _ q (le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone _) (le_trans' K O.toCone _ _ _ tn hn))
  refine ⟨q2, ?_⟩
  have hA : O.nn (As K l kz a t) :=
    lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (O.nn_sq _) (dot3_nn K O.toCone _)) l
  have hz : Le K O.toCone (K.mul ν (Zs K l kz a t)) (Q K ν h (Zs K l kz a) (As K l kz a) t) :=
    ⟨K.mul (K.mul h (K.mul ν ν)) (As K l kz a t), O.nn_mul _ _ (O.nn_mul _ _ hh (O.nn_sq ν)) hA, rfl⟩
  rw [← hZ0] at q2
  exact le_of_mul_le K O ν _ _ hν hν0 (le_trans' K O.toCone _ _ _ hz q2)

end Gen

end EnstLocalTime

#print axioms EnstLocalTime.local_time
