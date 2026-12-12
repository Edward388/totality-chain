/-
  ns/EventRegU.lean — T37 cycle 1321 (goal G791 — done): the truncation-free form of EventReg, over an ordered field.
  Under the cfl_global hypotheses, h, ν ≠ 0, the step bound hν·c_M ≤ 1, c = 135ι², W = E_0 + hν·Z_0 and a time
  T = (n + 1)hν with
      2c·W ≤ ν²·T,
  there is t ≤ n with
    event_reg_uniform   c·Q_{t+1} ≤ ν³  and  Q_{t+1+s} ≤ Q_{t+1} for all s,
  where neither the waiting time 2cW/ν² nor the final bound (Z ≤ ν²/c after t + 1) depends on the truncation.

  Lean 4 core plus ns/EventReg.
-/
import ns.EventReg

namespace EventRegU
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGalerkin EnstGlobal CFLStep CFLGlobal EventSmall EventReg

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
theorem event_reg_uniform (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1)
    (ι h ν Es : R) (hh : O.nn h) (hν : O.nn ν) (hh0 : h ≠ K.zero) (hν0 : ν ≠ K.zero) (hEs : O.nn Es)
    (hstepM : Le K O.toCone (K.mul (K.mul h ν) (cM K M)) K.one)
    (a N : Nat → I → V3 R)
    (hs : ∀ t r, Step K h ν (wt K kz r) (a (t + 1) r) (a t r) (N t r))
    (hneut : ∀ t, lsum K (fun r => dot3 K (N t r) (a t r)) l = K.zero)
    (hP : ∀ t, Le K O.toCone (lsum K (fun r => dot3 K (N t r) (N t r)) l)
      (lsum K (fun r => dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)) l))
    (hcfl : Le K O.toCone (beta K M ι h ν Es) (K.mul h ν))
    (h0 : Le K O.toCone (K.add (lsum K (fun r => dot3 K (a 0 r) (a 0 r)) l)
      (K.mul (beta K M ι h ν Es) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a 0 r) (a 0 r))) l))) Es) (n : Nat)
    (htime : Le K O.toCone
      (K.mul (K.add K.one K.one) (K.mul (K.mul (castN K 135) (K.mul ι ι))
        (K.add (lsum K (fun r => dot3 K (a 0 r) (a 0 r)) l)
          (K.mul (K.mul h ν) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a 0 r) (a 0 r))) l)))))
      (K.mul (K.mul ν ν) (K.mul (castN K (n + 1)) (K.mul h ν)))) :
    ∃ t, t < n + 1 ∧
      Le K O.toCone (K.mul (K.mul (castN K 135) (K.mul ι ι)) (Q K ν h (Zs K l kz a) (As K l kz a) (t + 1))) (K.mul ν (K.mul ν ν)) ∧
      ∀ s, Le K O.toCone (Q K ν h (Zs K l kz a) (As K l kz a) (t + 1 + s)) (Q K ν h (Zs K l kz a) (As K l kz a) (t + 1)) := by
  have hc : O.nn (K.mul (castN K 135) (K.mul ι ι)) := O.nn_mul _ _ (RatModel.nn_cast K O.toCone 135) (O.nn_sq ι)
  have nW : O.nn (K.add (lsum K (fun r => dot3 K (a 0 r) (a 0 r)) l)
      (K.mul (K.mul h ν) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a 0 r) (a 0 r))) l))) :=
    O.nn_add _ _ (lsum_nn K O.toCone _ (fun r => dot3_nn K O.toCone _) l)
      (O.nn_mul _ _ (O.nn_mul _ _ hh hν) (lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (dot3_nn K O.toCone _) (dot3_nn K O.toCone _)) l))
  -- ν + hν²c_M ≤ ν + ν
  have f1 : Le K O.toCone (K.add ν (K.mul (K.mul h (K.mul ν ν)) (cM K M))) (K.add ν ν) := by
    have m := le_mul_nn K O.toCone ν _ _ hν hstepM
    refine le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone ν) (le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩
      (le_trans' K O.toCone _ _ _ m ⟨K.zero, O.nn_zero, ?_⟩))
    · show K.add (K.mul (K.mul h (K.mul ν ν)) (cM K M)) K.zero = K.mul ν (K.mul (K.mul h ν) (cM K M))
      lib_ring
    · show K.add (K.mul ν K.one) K.zero = ν
      lib_ring
  have g1 := le_mul_nn K O.toCone (K.mul (castN K 135) (K.mul ι ι)) _ _ hc (ForceSob.le_mul_right' K O.toCone f1 nW)
  have g2 := le_mul_nn K O.toCone ν _ _ hν htime
  refine event_reg K O inv mul_inv h10 l kz hd h1 M hM ι h ν Es hh hν hh0 hν0 hEs a N hs hneut hP hcfl h0 n
    (le_trans' K O.toCone _ _ _ g1 (le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩ (le_trans' K O.toCone _ _ _ g2 ⟨K.zero, O.nn_zero, ?_⟩)))
  · lib_ring
  · lib_ring

end Gen

end EventRegU

#print axioms EventRegU.event_reg_uniform
