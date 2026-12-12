/-
  ns/EventDecay.lean — T37 cycle 1341 (goal G799 — done): eventual exponential enstrophy decay for arbitrary data,
  over an ordered field. Under the cfl_global hypotheses, h, ν ≠ 0, hν·c_M ≤ 1, c = 135ι², W = E_0 + hν·Z_0 and
  2·(2c·W) ≤ ν²·T, T = (n + 1)hν, there is t ≤ n with
    event_decay   2c·Q_{t+1} ≤ ν³   and   (2 + 2hν)ˢ·Q_{t+1+s} ≤ (2 + hν)ˢ·Q_{t+1} for every s,
  Q = νZ + hν²A: after a waiting time independent of the truncation the enstrophy decays geometrically, rate ≈ ν/2.

  Lean 4 core plus ns/EventH2 (good_time), ns/EnstExp (proj_exp).
-/
import ns.EventH2
import ns.EnstExp

namespace EventDecay
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGalerkin EnstGlobal CFLStep CFLGlobal EventSmall EventReg
  EventH2

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
theorem event_decay (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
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
      (K.mul (K.add K.one K.one) (K.mul (K.add (K.mul (castN K 135) (K.mul ι ι)) (K.mul (castN K 135) (K.mul ι ι)))
        (K.add (lsum K (fun r => dot3 K (a 0 r) (a 0 r)) l)
          (K.mul (K.mul h ν) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a 0 r) (a 0 r))) l)))))
      (K.mul (K.mul ν ν) (K.mul (castN K (n + 1)) (K.mul h ν)))) :
    ∃ t, t < n + 1 ∧
      Le K O.toCone (K.mul (K.add (K.mul (castN K 135) (K.mul ι ι)) (K.mul (castN K 135) (K.mul ι ι)))
        (Q K ν h (Zs K l kz a) (As K l kz a) (t + 1))) (K.mul ν (K.mul ν ν)) ∧
      ∀ s, Le K O.toCone (K.mul (pw K (K.add (K.add K.one K.one) (K.add (K.mul h ν) (K.mul h ν))) s)
          (Q K ν h (Zs K l kz a) (As K l kz a) (t + 1 + s)))
        (K.mul (pw K (K.add (K.add K.one K.one) (K.mul h ν)) s) (Q K ν h (Zs K l kz a) (As K l kz a) (t + 1))) := by
  have hc : O.nn (K.mul (castN K 135) (K.mul ι ι)) := O.nn_mul _ _ (RatModel.nn_cast K O.toCone 135) (O.nn_sq ι)
  have ⟨t, ht, hq⟩ := good_time K O inv mul_inv h10 l kz hd h1 M hM ι h ν Es
    (K.add (K.mul (castN K 135) (K.mul ι ι)) (K.mul (castN K 135) (K.mul ι ι)))
    hh hν hh0 hν0 hEs (O.nn_add _ _ hc hc) hstepM a N hs hneut hP hcfl h0 n htime
  refine ⟨t, ht, hq, fun s => ?_⟩
  exact EnstExp.proj_exp K O inv mul_inv h10 l kz hd h1 M hM ι h ν hh hν hν0
    (fun s => a (t + 1 + s)) (fun s => N (t + 1 + s)) (fun s => hP (t + 1 + s)) (fun s r => hs (t + 1 + s) r) hq s

end Gen

end EventDecay

#print axioms EventDecay.event_decay
