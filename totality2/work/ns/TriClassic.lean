/-
  ns/TriClassic.lean — T37 (goal G859c2-s3y): ns/TriData with Y = Z_0, the classical smallness form: in an Archimedean
  ordered field, if 9·Cf·(E_0 + β·Z_0)·Z_0 ≤ ν⁴ and κν ≤ 1, then Z_t ≤ 3·Z_0 for every t, uniform in the truncation.
    classic_global
  Lean 4 core plus ns/TriData.
-/
import ns.TriData

namespace TriClassic
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ModeCount CubeCount
  ForceUniform NormCompare EnstGalerkin LatticeSum AsumCubic EnstStep EnstGlobal BadCount

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
/-- **Classical small data: 9·Cf·(E_0 + β·Z_0)·Z_0 ≤ ν⁴ ⇒ Z_t ≤ 3·Z_0 for every t.** -/
theorem classic_global (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (ι : R) (u N : Nat → I → V3 R) (M : Nat) (hM1 : 1 ≤ M)
    (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (h ν κ : R) (hh : O.nn h) (hν : O.nn ν)
    (hs : ∀ t r, Step K h ν (wt K kz r) (u (t + 1) r) (u t r) (N t r))
    (hP : ∀ t, Le K O.toCone (lsum K (fun r => dot3 K (N t r) (N t r)) l)
      (lsum K (fun r => dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (u t) (u t) r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (u t) (u t) r)) l))
    (hcfl : Le K O.toCone (K.mul h (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (castN K (M + 1)) (castN K (M + 1)))))
      κ) (hκ : O.nn κ)
    (Es : R) (hEs : O.nn Es) (hν0 : ν ≠ K.zero)
    (hκν : Le K O.toCone (K.mul κ ν) K.one)
    (hneut : ∀ t, lsum K (fun r => dot3 K (N t r) (u t r)) l = K.zero)
    (hcflE : Le K O.toCone (CFLGlobal.beta K M ι h ν Es) (K.mul h ν))
    (h0 : Le K O.toCone (K.add (lsum K (fun r => dot3 K (u 0 r) (u 0 r)) l)
        (K.mul (CFLGlobal.beta K M ι h ν Es) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (u 0 r) (u 0 r))) l))) Es)
    (hhν0 : K.mul h ν ≠ K.zero)
    (harch : ∃ n, Le K O.toCone (K.add (lsum K (fun r => dot3 K (u 0 r) (u 0 r)) l)
        (K.mul (CFLGlobal.beta K M ι h ν Es) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (u 0 r) (u 0 r))) l)))
      (K.mul (K.mul (K.mul h ν) (castN K n)) (TriSum.Zf K l (wt K kz) u 0)))
    (hY : Le K O.toCone (K.mul (K.mul (K.mul (K.add (K.add K.one K.one) K.one) (K.add (K.add K.one K.one) K.one)) (TriClose.Cf K ι)) (K.mul (K.add (lsum K (fun r => dot3 K (u 0 r) (u 0 r)) l)
        (K.mul (CFLGlobal.beta K M ι h ν Es) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (u 0 r) (u 0 r))) l))) (TriSum.Zf K l (wt K kz) u 0)))
      (K.mul (K.mul ν ν) (K.mul ν ν)))
    (hc0 : K.mul (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one)) ν ≠ K.zero):
    ∀ t, Le K O.toCone (TriSum.Zf K l (wt K kz) u t) (K.mul (K.add (K.add K.one K.one) K.one) (TriSum.Zf K l (wt K kz) u 0)) :=
  TriData.data_global K O inv mul_inv h10 l kz hd h1 ι u N M hM1 hM h ν κ hh hν hs hP hcfl hκ Es (TriSum.Zf K l (wt K kz) u 0) hEs
    (lsum_nn K O.toCone _ (fun _ => O.nn_mul _ _ (dot3_nn K O.toCone _) (dot3_nn K O.toCone _)) l) hν0 hκν hneut hcflE h0 hhν0 harch hY hc0
    (le_refl' K O.toCone _)

end Gen

end TriClassic

#print axioms TriClassic.classic_global
