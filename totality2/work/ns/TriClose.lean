/-
  ns/TriClose.lean — T37 (goal G859c2-s3k, pieces hmix and close): the summed explicit Galerkin enstrophy steps with a
  cubic remainder, uniform in the truncation, over an ordered field. For a run u_t on integer modes (nonzero, distinct
  on l, |k|_∞ ≤ M + 1, 1 ≤ M) with (1 + hν|k|²)u_{t+1} = u_t + h·N(u_t, u_t):
      hmix:  (λ+λ)(μ+μ)·S_t ≤ (λ+λ)μ²·A_{t+1} + λ²·A_t + C·Z_t³        (every μ, λ ≥ 0)
      close: (h+h)·ν⁴·Σ_{t<n} A_{t+1} ≤ m·ν·Z_0 + (h+h)·ν⁴·A_0 + (h+h)·C·Σ_{t<n} Z_t³,   m = (ν²+ν²)(1+1),
  C = (ι²·5·216)²·4 (ns/ForceY). hmix is YoungMixed.mixed_young with TriCS.tri_cs and ForceY.force_y; close is
  TriSum.asum_tri with μ = ν, λ = ν², where D + a + b = mν² holds exactly.
    Cf, hmix, tri_close
  Lean 4 core plus ns/TriSum, ns/TriCS, ns/YoungMixed, ns/ForceY.
-/
import ns.TriSum
import ns.TriCS
import ns.YoungMixed
import ns.ForceY

namespace TriClose
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ModeCount CubeCount
  ForceUniform NormCompare EnstGalerkin LatticeSum AsumCubic EnstStep

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

/-- the constant C = (ι²·5·216)²·4 of ForceY.force_y -/
def Cf (ι : R) : R :=
  K.mul (K.mul (K.mul (K.mul ι ι) (K.mul (K.add K.one (K.add (K.add K.one K.one) (K.add K.one K.one)))
      (K.add (castN K 108) (castN K 108))))
    (K.mul (K.mul ι ι) (K.mul (K.add K.one (K.add (K.add K.one K.one) (K.add K.one K.one)))
      (K.add (castN K 108) (castN K 108))))) (K.add (K.add K.one K.one) (K.add K.one K.one))

theorem cf_nn (ι : R) : O.nn (Cf K ι) :=
  O.nn_mul _ _ (O.nn_sq _)
    (O.nn_add _ _ (O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone))
      (O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)))

include mul_inv h10 in
/-- **The per-step mixed bound for the Galerkin run.** -/
theorem hmix (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (ι : R) (u : Nat → I → V3 R) (M : Nat) (hM1 : 1 ≤ M)
    (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (μ lam : R) (hl : O.nn lam) (t : Nat) :
    Le K O.toCone
      (K.mul (K.mul (K.add lam lam) (K.add μ μ))
        (TriSum.Sf K l (wt K kz) u (fun s => Nl K l (TriadSparse.delta K kz) ι (kv K kz) (u s) (u s)) t))
      (K.add (K.add (K.mul (K.mul (K.add lam lam) (K.mul μ μ)) (TriSum.Af K l (wt K kz) u (t + 1)))
          (K.mul (K.mul lam lam) (TriSum.Af K l (wt K kz) u t)))
        (K.mul (Cf K ι) (K.mul (TriSum.Zf K l (wt K kz) u t)
          (K.mul (TriSum.Zf K l (wt K kz) u t) (TriSum.Zf K l (wt K kz) u t))))) := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have hA : ∀ s, O.nn (TriSum.Af K l (wt K kz) u s) := fun s =>
    lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (O.nn_mul _ _ (hw r) (hw r)) (dot3_nn K O.toCone (u s r))) l
  have hZ : O.nn (TriSum.Zf K l (wt K kz) u t) :=
    lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (hw r) (dot3_nn K O.toCone (u t r))) l
  have hY : O.nn (lsum K (fun r => dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (u t) (u t) r)
      (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (u t) (u t) r)) l) :=
    lsum_nn K O.toCone _ (fun r => dot3_nn K O.toCone _) l
  exact YoungMixed.mixed_young K O _ _ _ _ _ _ μ lam (hA (t + 1)) hY (hA t) hZ (cf_nn K O ι) hl
    (TriCS.tri_cs K O l (wt K kz) (u (t + 1)) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (u t) (u t)))
    (ForceY.force_y K O inv mul_inv h10 l kz hd h1 ι (u t) M hM1 hM)

include mul_inv h10 in
/-- **The summed steps: (h+h)ν⁴·ΣA_{t+1} ≤ mνZ_0 + (h+h)ν⁴A_0 + (h+h)C·ΣZ_t³, uniform in M.** -/
theorem tri_close (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (ι : R) (u : Nat → I → V3 R) (M : Nat) (hM1 : 1 ≤ M)
    (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (h ν : R) (hh : O.nn h) (hν : O.nn ν)
    (hs : ∀ t r, Step K h ν (wt K kz r) (u (t + 1) r) (u t r)
      (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (u t) (u t) r)) (n : Nat) :
    Le K O.toCone
      (K.mul (K.add h h) (K.mul (K.mul (K.mul ν ν) (K.mul ν ν)) (sumN K (fun t => TriSum.Af K l (wt K kz) u (t + 1)) n)))
      (K.add (K.add (K.mul (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one))
            (K.mul ν (TriSum.Zf K l (wt K kz) u 0)))
          (K.mul (K.add h h) (K.mul (K.mul (K.mul ν ν) (K.mul ν ν)) (TriSum.Af K l (wt K kz) u 0))))
        (K.mul (K.add h h) (K.mul (Cf K ι) (sumN K (fun t => K.mul (TriSum.Zf K l (wt K kz) u t)
          (K.mul (TriSum.Zf K l (wt K kz) u t) (TriSum.Zf K l (wt K kz) u t))) n)))) := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have h2 : O.nn (K.add K.one K.one) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  have hm : O.nn (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one)) :=
    O.nn_mul _ _ (O.nn_add _ _ (O.nn_sq ν) (O.nn_sq ν)) h2
  have hb : O.nn (K.mul (K.mul ν ν) (K.mul ν ν)) := O.nn_sq _
  have hmx : ∀ t, Le K O.toCone
      (K.mul (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one))
        (K.mul ν (TriSum.Sf K l (wt K kz) u (fun s => Nl K l (TriadSparse.delta K kz) ι (kv K kz) (u s) (u s)) t)))
      (K.add (K.add (K.mul (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.mul ν ν)) (TriSum.Af K l (wt K kz) u (t + 1)))
          (K.mul (K.mul (K.mul ν ν) (K.mul ν ν)) (TriSum.Af K l (wt K kz) u t)))
        (K.mul (Cf K ι) (K.mul (TriSum.Zf K l (wt K kz) u t)
          (K.mul (TriSum.Zf K l (wt K kz) u t) (TriSum.Zf K l (wt K kz) u t))))) := fun t =>
    le_trans' K O.toCone _ _ _ (le_of_eq3 K O _ _ (by lib_ring))
      (hmix K O inv mul_inv h10 l kz hd h1 ι u M hM1 hM ν (K.mul ν ν) (O.nn_sq ν) t)
  have hD : Le K O.toCone
      (K.add (K.mul (K.mul ν ν) (K.mul ν ν))
        (K.add (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.mul ν ν)) (K.mul (K.mul ν ν) (K.mul ν ν))))
      (K.mul (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one)) (K.mul ν ν)) :=
    le_of_eq3 K O _ _ (by lib_ring)
  exact TriSum.asum_tri K O l h ν _ _ _ (Cf K ι) _ hh hν hm hb (wt K kz) hw u
    (fun s => Nl K l (TriadSparse.delta K kz) ι (kv K kz) (u s) (u s)) hs hmx hD n

end Gen

end TriClose

#print axioms TriClose.cf_nn
#print axioms TriClose.hmix
#print axioms TriClose.tri_close
