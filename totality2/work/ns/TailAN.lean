/-
  ns/TailAN.lean — G795-C3L-3d-5: ns/TailA with hβ, hαg asked only for t < n (ns/CloseEpsN).
    close_tailN
  Lean 4 core plus ns/TailA, ns/CloseEpsN.
-/
import ns.TailA
import ns.CloseEpsN

namespace TailAN
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGlobal EnstGalerkin ForceTwoScale ForceBilin EnstDiff
  ForceDiff EnstGronwall LatticeSum EnstLipschitz TruncDefect TruncError WeightSplit TruncCloseErr ErrEps TailA

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
/-- **Closeness with the tail bound from an H² level.** -/
theorem close_tailN (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (Rc t0 : Nat) (hRM : Rc ≤ M)
    (Rb R' t1 : Nat) (hR' : R' ≤ M)
    (ι h ν g : R) (hh : O.nn h) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (a b : Nat → I → V3 R) (n : Nat)
    (ha : ∀ t r, Step K h ν (wt K kz r) (a (t + 1) r) (a t r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r))
    (hb : ∀ t r, Step K h ν (wt K kz r) (b (t + 1) r) (b t r)
      (Nl K (l.filter (lowB Rb kz)) (TriadSparse.delta K kz) ι (kv K kz) (b t) (b t) r))
    (hβ : ∀ t, t < n → Le K O.toCone (betaT K inv ι Rc t0 l kz a t) (K.mul ν ν))
    (hg : Le K O.toCone K.one g) (hαg : ∀ t, t < n → Le K O.toCone (K.add ν (K.mul h (alphaT K inv ι Rc l kz a b t))) (K.mul ν g))
    (Zb Ab SA : R)
    (hk1 : O.nn (kap1 K inv ι Rb R' t1)) (hk3 : O.nn (kap3 K ι))
    (hsup : ∀ t, t < n → Le K O.toCone (Zs K l kz b t) Zb)
    (hAb : ∀ t, t < n → Le K O.toCone (As K l kz b t) Ab)
    (hSA : Le K O.toCone (sumN K (fun t => K.mul h (As K l kz b t)) n) SA)
    (hc : O.nn (K.add (K.mul (kap1 K inv ι Rb R' t1) Zb)
      (K.mul (kap3 K ι) (K.mul (K.mul (iv K inv (Rb + 1)) (iv K inv (Rb + 1))) Ab)))) :
    Le K O.toCone (Q K ν h (Zs K l kz (dS K a b)) (As K l kz (dS K a b)) n)
      (K.mul (GoodGron.gprod K (fun _ => g) n) (K.add (Q K ν h (Zs K l kz (dS K a b)) (As K l kz (dS K a b)) 0)
        (K.mul (two K) (K.mul (K.add (K.mul (kap1 K inv ι Rb R' t1) Zb)
          (K.mul (kap3 K ι) (K.mul (K.mul (iv K inv (Rb + 1)) (iv K inv (Rb + 1))) Ab))) SA)))) :=
  CloseEpsN.close_epsN K O inv mul_inv h10 l kz hd h1 M hM Rc t0 hRM Rb R' t1 hR' ι h ν g hh hν hν0 a b n ha hb hβ hg hαg
    Zb _ SA hk1 hk3 hsup
    (fun t ht => le_trans' K O.toCone _ _ _ (hz_le K O inv mul_inv h10 l kz Rb b t)
      (le_mul_nn K O.toCone _ _ _ (O.nn_sq _) (hAb t ht))) hSA hc

end Gen
end TailAN

#print axioms TailAN.close_tailN
