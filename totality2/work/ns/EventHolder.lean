/-
  ns/EventHolder.lean — T37 cycle 1355 (goal G804 — done): eventual Hölder-1/2 equicontinuity for arbitrary data,
  over an ordered field. Under the cfl_global hypotheses, h, ν ≠ 0, hν·c_M ≤ 1, c = 135ι², W = E_0 + hν·Z_0 and
  4c·W ≤ ν²·T (T = (n + 1)hν), there is t ≤ n such that, with Q* = Q_{t+1},
    event_holder   2c·Q* ≤ ν³  and  ν³·Σ_r |a_{t+1+s+k,r} − a_{t+1+s,r}|² ≤ k·(4h(cQ* + ν³)Q*)  for all s, k,
  a time modulus independent of the truncation after a truncation-free waiting time.

  Lean 4 core plus ns/EventH2 (good_time), ns/HolderSmall.
-/
import ns.EventH2
import ns.HolderSmall

namespace EventHolder
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGalerkin EnstGlobal CFLStep CFLGlobal EventSmall EventReg
  EventH2

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
theorem event_holder (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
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
      ∀ s k, Le K O.toCone
        (K.mul (K.mul ν (K.mul ν ν)) (lsum K (fun r => dot3 K (EnstDiff.sub3 K (a (t + 1 + (s + k)) r) (a (t + 1 + s) r))
          (EnstDiff.sub3 K (a (t + 1 + (s + k)) r) (a (t + 1 + s) r))) l))
        (K.mul (castN K k) (K.mul (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) h)
          (K.mul (K.add (K.mul (K.mul (castN K 135) (K.mul ι ι)) (Q K ν h (Zs K l kz a) (As K l kz a) (t + 1))) (K.mul ν (K.mul ν ν)))
            (Q K ν h (Zs K l kz a) (As K l kz a) (t + 1))))) := by
  have hc : O.nn (K.mul (castN K 135) (K.mul ι ι)) := O.nn_mul _ _ (RatModel.nn_cast K O.toCone 135) (O.nn_sq ι)
  have ⟨t, ht, hq⟩ := good_time K O inv mul_inv h10 l kz hd h1 M hM ι h ν Es
    (K.add (K.mul (castN K 135) (K.mul ι ι)) (K.mul (castN K 135) (K.mul ι ι)))
    hh hν hh0 hν0 hEs (O.nn_add _ _ hc hc) hstepM a N hs hneut hP hcfl h0 n htime
  refine ⟨t, ht, hq, fun s k => ?_⟩
  exact HolderSmall.holder_small K O inv mul_inv h10 l kz hd h1 M hM ι h ν hh hν hν0
    (fun j => a (t + 1 + j)) (fun j => N (t + 1 + j)) (fun j => hP (t + 1 + j)) (fun j r => hs (t + 1 + j) r) hq s k

end Gen

end EventHolder

#print axioms EventHolder.event_holder
