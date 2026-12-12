/-
  ns/TriGlobal.lean — T37 (goal G859c2-s3r): the eventual bound of ns/TriEventual for one Leray-projected Galerkin run,
  with the enstrophy sum supplied by the CFL energy bound of ns/CFLGlobal (c = hν, B = E_0 + β·Z_0): if
  E_0 + β·Z_0 ≤ hν(T + 1)·Y and the CFL budget with Y holds for Nw ≥ T steps, then Z_t ≤ Zb for every t ≥ T + 1,
  uniform in the truncation, over an ordered field.
    eventual_global
  Lean 4 core plus ns/TriEventual.
-/
import ns.TriEventual

namespace TriGlobal
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ModeCount CubeCount
  ForceUniform NormCompare EnstGalerkin LatticeSum AsumCubic EnstStep EnstGlobal BadCount

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
/-- **Leray's eventual bound for the projected scheme: Z_t ≤ Zb for t ≥ T + 1, from the data at time 0.** -/
theorem eventual_global (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (ι : R) (u N : Nat → I → V3 R) (M : Nat) (hM1 : 1 ≤ M)
    (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (h ν κ : R) (hh : O.nn h) (hν : O.nn ν)
    (hs : ∀ t r, Step K h ν (wt K kz r) (u (t + 1) r) (u t r) (N t r))
    (hP : ∀ t, Le K O.toCone (lsum K (fun r => dot3 K (N t r) (N t r)) l)
      (lsum K (fun r => dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (u t) (u t) r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (u t) (u t) r)) l))
    (hcfl : Le K O.toCone (K.mul h (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (castN K (M + 1)) (castN K (M + 1)))))
      κ) (hκ : O.nn κ)
    (Es Y : R) (hEs : O.nn Es)
    (hneut : ∀ t, lsum K (fun r => dot3 K (N t r) (u t r)) l = K.zero)
    (hcflE : Le K O.toCone (CFLGlobal.beta K M ι h ν Es) (K.mul h ν))
    (h0 : Le K O.toCone (K.add (lsum K (fun r => dot3 K (u 0 r) (u 0 r)) l)
        (K.mul (CFLGlobal.beta K M ι h ν Es) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (u 0 r) (u 0 r))) l))) Es)
    (T Nw : Nat) (hTN : T ≤ Nw) (Zb : R) (hZb : O.nn Zb)
    (hcT0 : K.mul (K.mul h ν) (castN K (T + 1)) ≠ K.zero)
    (hBY : Le K O.toCone (K.add (lsum K (fun r => dot3 K (u 0 r) (u 0 r)) l)
          (K.mul (CFLGlobal.beta K M ι h ν Es) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (u 0 r) (u 0 r))) l)))
      (K.mul (K.mul (K.mul h ν) (castN K (T + 1))) Y))
    (hc0 : K.mul (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one)) ν ≠ K.zero)
    (hbud : Le K O.toCone
      (K.add (K.add (K.mul (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one)) (K.mul ν Y))
          (K.mul (K.add κ κ) (K.mul (K.mul (K.mul ν ν) (K.mul ν ν)) Y)))
        (K.mul (K.mul (K.add h h) (TriClose.Cf K ι)) (K.mul (castN K Nw) (K.mul Zb (K.mul Zb Zb)))))
      (K.mul (K.mul (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one)) ν) Zb)) :
    ∀ m, Le K O.toCone (TriSum.Zf K l (wt K kz) u (m + T + 1)) Zb :=
  TriEventual.eventualP K O inv mul_inv h10 l kz hd h1 ι u N M hM1 hM h ν κ hh hν hs hP hcfl hκ (K.mul h ν) _ Y
    (O.nn_mul _ _ hh hν)
    (TriJoint.zsum_of_global K O inv mul_inv h10 l kz hd h1 M hM ι h ν Es hh hν hEs u N hs hneut hP hcflE h0)
    T Nw hTN Zb hZb hcT0 hBY hc0 hbud

end Gen

end TriGlobal

#print axioms TriGlobal.eventual_global
