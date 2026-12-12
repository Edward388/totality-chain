/-
  ns/TriCFL.lean — T37 (goal G859c2-s3o, piece a): the local-time enstrophy bound of ns/TriLocal under a CFL coupling,
  restartable at every time, over an ordered field. On modes with |k|_∞ ≤ M + 1 the palinstrophy obeys
  A ≤ 3(M+1)²·Z (WtBound.a_le_z), so if h·3(M+1)² ≤ κ the term (h+h)ν⁴A_s of the TriLocal budget is at most
  (κ+κ)ν⁴Z_s: with c = m′ν, K₃ = (h+h)C,
      c·Z_s + (κ+κ)ν⁴·Z_s + K₃·N·Zb³ ≤ c·Zb   ⇒   Z_{s+t} ≤ Zb for t ≤ N,
  for every start s (no restart point needed).
    a_term, cfl_at
  Lean 4 core plus ns/TriLocal, ns/WtBound.
-/
import ns.TriLocal
import ns.WtBound

namespace TriCFL
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ModeCount CubeCount
  ForceUniform NormCompare EnstGalerkin LatticeSum AsumCubic EnstStep EnstGlobal BadCount

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

/-- (h+h)ν⁴·A ≤ (κ+κ)ν⁴·Z when h·3(M+1)² ≤ κ -/
theorem a_term (l : List I) (kz : I → Mode) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (v : I → V3 R)
    (h ν κ : R) (hh : O.nn h)
    (hcfl : Le K O.toCone (K.mul h (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (castN K (M + 1)) (castN K (M + 1)))))
      κ) :
    Le K O.toCone
      (K.mul (K.add h h) (K.mul (K.mul (K.mul ν ν) (K.mul ν ν))
        (lsum K (fun r => K.mul (K.mul (wt K kz r) (wt K kz r)) (dot3 K (v r) (v r))) l)))
      (K.mul (K.add κ κ) (K.mul (K.mul (K.mul ν ν) (K.mul ν ν))
        (lsum K (fun r => K.mul (wt K kz r) (dot3 K (v r) (v r))) l))) := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have hZ : O.nn (lsum K (fun r => K.mul (wt K kz r) (dot3 K (v r) (v r))) l) :=
    lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (hw r) (dot3_nn K O.toCone (v r))) l
  have az : Le K O.toCone (lsum K (fun r => K.mul (K.mul (wt K kz r) (wt K kz r)) (dot3 K (v r) (v r))) l)
      (K.mul (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (castN K (M + 1)) (castN K (M + 1))))
        (lsum K (fun r => K.mul (wt K kz r) (dot3 K (v r) (v r))) l)) :=
    WtBound.a_le_z K O l kz M hM v
  have m1 := le_mul_nn K O.toCone (K.add h h) _ _ (O.nn_add _ _ hh hh)
    (le_mul_nn K O.toCone (K.mul (K.mul ν ν) (K.mul ν ν)) _ _ (O.nn_sq _) az)
  have hW : O.nn (K.mul h (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (castN K (M + 1)) (castN K (M + 1))))) :=
    O.nn_mul _ _ hh (O.nn_mul _ _ (O.nn_add _ _ (O.nn_add _ _ (RatModel.nn_one' K O.toCone)
      (RatModel.nn_one' K O.toCone)) (RatModel.nn_one' K O.toCone)) (O.nn_sq _))
  have m2 := TriadBound.le_mul_both K O.toCone _ _ _ _ (O.nn_add _ _ hW hW)
    (O.nn_mul _ _ (O.nn_sq (K.mul ν ν)) hZ) (le_add' K O.toCone _ _ _ _ hcfl hcfl)
    (le_refl' K O.toCone (K.mul (K.mul (K.mul ν ν) (K.mul ν ν)) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (v r) (v r))) l)))
  exact le_trans' K O.toCone _ _ _ m1 (le_trans' K O.toCone _ _ _ (le_of_eq3 K O _ _ (by lib_ring)) m2)

include mul_inv h10 in
/-- **Under h·3(M+1)² ≤ κ: c·Z_s + (κ+κ)ν⁴Z_s + K₃N·Zb³ ≤ c·Zb ⇒ Z_{s+t} ≤ Zb for t ≤ N.** -/
theorem cfl_at (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (ι : R) (u : Nat → I → V3 R) (M : Nat) (hM1 : 1 ≤ M)
    (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (h ν κ : R) (hh : O.nn h) (hν : O.nn ν)
    (hs : ∀ t r, Step K h ν (wt K kz r) (u (t + 1) r) (u t r)
      (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (u t) (u t) r))
    (hcfl : Le K O.toCone (K.mul h (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (castN K (M + 1)) (castN K (M + 1)))))
      κ)
    (s N : Nat) (Zb : R) (hZb : O.nn Zb)
    (hc0 : K.mul (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one)) ν ≠ K.zero)
    (hbud : Le K O.toCone
      (K.add (K.add (K.mul (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one))
            (K.mul ν (TriSum.Zf K l (wt K kz) u s)))
          (K.mul (K.add κ κ) (K.mul (K.mul (K.mul ν ν) (K.mul ν ν)) (TriSum.Zf K l (wt K kz) u s))))
        (K.mul (K.mul (K.add h h) (TriClose.Cf K ι)) (K.mul (castN K N) (K.mul Zb (K.mul Zb Zb)))))
      (K.mul (K.mul (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one)) ν) Zb))
    (t : Nat) (ht : t ≤ N) : Le K O.toCone (TriSum.Zf K l (wt K kz) u (s + t)) Zb := by
  have at0 := a_term K O l kz M hM (u s) h ν κ hh hcfl
  have b : Le K O.toCone
      (K.add (K.add (K.mul (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one))
            (K.mul ν (TriSum.Zf K l (wt K kz) (fun t => u (s + t)) 0)))
          (K.mul (K.add h h) (K.mul (K.mul (K.mul ν ν) (K.mul ν ν)) (TriSum.Af K l (wt K kz) (fun t => u (s + t)) 0))))
        (K.mul (K.mul (K.add h h) (TriClose.Cf K ι)) (K.mul (castN K N) (K.mul Zb (K.mul Zb Zb)))))
      (K.mul (K.mul (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one)) ν) Zb) :=
    le_trans' K O.toCone _ _ _
      (le_add' K O.toCone _ _ _ _ (le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone _) at0) (le_refl' K O.toCone _)) hbud
  exact TriLocal.tri_local K O inv mul_inv h10 l kz hd h1 ι (fun t => u (s + t)) M hM1 hM h ν hh hν
    (fun t r => hs (s + t) r) N Zb hZb hc0 b t ht

end Gen

end TriCFL

#print axioms TriCFL.a_term
#print axioms TriCFL.cfl_at
