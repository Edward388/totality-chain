/-
  ns/TriWindow.lean — T37 (goal G859c2-s3l): the summed explicit Galerkin enstrophy steps on a window [m, m + n] where
  the enstrophy stays below Zb, uniform in the truncation, over an ordered field. If Z_{m+t} ≤ Zb for t < n then
      (h+h)·ν⁴·Σ_{t<n} A_{m+t+1} ≤ m′·ν·Z_m + (h+h)·ν⁴·A_m + (h+h)·(C·(n·Zb³)),   m′ = (ν²+ν²)(1+1),
  C = (ι²·5·216)²·4: TriClose.tri_close for the shifted run t ↦ u_{m+t}, and SumConst.sum_le_const for Σ Z³.
    cube_le, tri_window
  Lean 4 core plus ns/TriClose, ns/SumConst, ns/TriadBound.
-/
import ns.TriClose
import ns.SumConst
import ns.TriadBound

namespace TriWindow
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ModeCount CubeCount
  ForceUniform NormCompare EnstGalerkin LatticeSum AsumCubic EnstStep

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

/-- 0 ≤ z ≤ b ⇒ z³ ≤ b³ -/
theorem cube_le (z b : R) (hz : O.nn z) (hb : O.nn b) (h : Le K O.toCone z b) :
    Le K O.toCone (K.mul z (K.mul z z)) (K.mul b (K.mul b b)) :=
  TriadBound.le_mul_both K O.toCone _ _ _ _ hz (O.nn_mul _ _ hb hb) h
    (TriadBound.le_mul_both K O.toCone _ _ _ _ hz hb h h)

include mul_inv h10 in
/-- **The window bound: (h+h)ν⁴·Σ_{t<n} A_{m+t+1} ≤ m′νZ_m + (h+h)ν⁴A_m + (h+h)C·n·Zb³.** -/
theorem tri_window (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (ι : R) (u : Nat → I → V3 R) (M : Nat) (hM1 : 1 ≤ M)
    (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (h ν : R) (hh : O.nn h) (hν : O.nn ν)
    (hs : ∀ t r, Step K h ν (wt K kz r) (u (t + 1) r) (u t r)
      (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (u t) (u t) r))
    (m n : Nat) (Zb : R) (hZb0 : O.nn Zb)
    (hZb : ∀ t, t < n → Le K O.toCone (TriSum.Zf K l (wt K kz) u (m + t)) Zb) :
    Le K O.toCone
      (K.mul (K.add h h) (K.mul (K.mul (K.mul ν ν) (K.mul ν ν))
        (sumN K (fun t => TriSum.Af K l (wt K kz) u (m + t + 1)) n)))
      (K.add (K.add (K.mul (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one))
            (K.mul ν (TriSum.Zf K l (wt K kz) u m)))
          (K.mul (K.add h h) (K.mul (K.mul (K.mul ν ν) (K.mul ν ν)) (TriSum.Af K l (wt K kz) u m))))
        (K.mul (K.add h h) (K.mul (TriClose.Cf K ι) (K.mul (castN K n) (K.mul Zb (K.mul Zb Zb)))))) := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have hZ : ∀ s, O.nn (TriSum.Zf K l (wt K kz) u s) := fun s =>
    lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (hw r) (dot3_nn K O.toCone (u s r))) l
  have tc := TriClose.tri_close K O inv mul_inv h10 l kz hd h1 ι (fun t => u (m + t)) M hM1 hM h ν hh hν
    (fun t r => hs (m + t) r) n
  have hsum : Le K O.toCone
      (sumN K (fun t => K.mul (TriSum.Zf K l (wt K kz) u (m + t))
        (K.mul (TriSum.Zf K l (wt K kz) u (m + t)) (TriSum.Zf K l (wt K kz) u (m + t)))) n)
      (K.mul (castN K n) (K.mul Zb (K.mul Zb Zb))) :=
    SumConst.sum_le_const K O (fun s => K.mul (TriSum.Zf K l (wt K kz) u s)
        (K.mul (TriSum.Zf K l (wt K kz) u s) (TriSum.Zf K l (wt K kz) u s))) _ m n
      (fun t ht => cube_le K O _ _ (hZ (m + t)) hZb0 (hZb t ht))
  have h2 : O.nn (K.add h h) := O.nn_add _ _ hh hh
  have hc := le_mul_nn K O.toCone (K.add h h) _ _ h2
    (le_mul_nn K O.toCone (TriClose.Cf K ι) _ _ (TriClose.cf_nn K O ι) hsum)
  exact le_trans' K O.toCone _ _ _ tc
    (le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone _) hc)

end Gen

end TriWindow

#print axioms TriWindow.cube_le
#print axioms TriWindow.tri_window
