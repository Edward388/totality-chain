/-
  ns/TriModerate.lean — T37 (goal G859c2-s3w): if Z_0 ≤ Y as well, the window [0, T] of ns/TriCover is covered by the
  CFL local bound from time 0 (ns/TriJoint.cfl_atP, budget of ns/TriExplicit with Z_0 ≤ Y), so Z_t ≤ 3Y for every t,
  uniform in the truncation, over an ordered field: global bound when 9·Cf·(E_0 + β·Z_0)·Y ≤ ν⁴ with Y ≥ Z_0.
    moderate_global
  Lean 4 core plus ns/TriCover.
-/
import ns.TriCover

namespace TriModerate
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ModeCount CubeCount
  ForceUniform NormCompare EnstGalerkin LatticeSum AsumCubic EnstStep EnstGlobal BadCount

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
/-- **Global bound: Z_0 ≤ Y and the explicit conditions ⇒ Z_t ≤ 3Y for every t.** -/
theorem moderate_global (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (ι : R) (u N : Nat → I → V3 R) (M : Nat) (hM1 : 1 ≤ M)
    (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (h ν κ : R) (hh : O.nn h) (hν : O.nn ν)
    (hs : ∀ t r, Step K h ν (wt K kz r) (u (t + 1) r) (u t r) (N t r))
    (hP : ∀ t, Le K O.toCone (lsum K (fun r => dot3 K (N t r) (N t r)) l)
      (lsum K (fun r => dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (u t) (u t) r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (u t) (u t) r)) l))
    (hcfl : Le K O.toCone (K.mul h (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (castN K (M + 1)) (castN K (M + 1)))))
      κ) (hκ : O.nn κ)
    (Es Y : R) (hEs : O.nn Es) (hYn : O.nn Y) (hν0 : ν ≠ K.zero)
    (hκν : Le K O.toCone (K.mul κ ν) K.one)
    (hneut : ∀ t, lsum K (fun r => dot3 K (N t r) (u t r)) l = K.zero)
    (hcflE : Le K O.toCone (CFLGlobal.beta K M ι h ν Es) (K.mul h ν))
    (h0 : Le K O.toCone (K.add (lsum K (fun r => dot3 K (u 0 r) (u 0 r)) l)
        (K.mul (CFLGlobal.beta K M ι h ν Es) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (u 0 r) (u 0 r))) l))) Es)
    (T : Nat) (hcT0 : K.mul (K.mul h ν) (castN K (T + 1)) ≠ K.zero)
    (hBY : Le K O.toCone (K.add (lsum K (fun r => dot3 K (u 0 r) (u 0 r)) l)
        (K.mul (CFLGlobal.beta K M ι h ν Es) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (u 0 r) (u 0 r))) l)))
      (K.mul (K.mul (K.mul h ν) (castN K (T + 1))) Y))
    (hq : Le K O.toCone (K.mul (K.mul (K.mul h ν) (castN K T)) Y) (K.add (lsum K (fun r => dot3 K (u 0 r) (u 0 r)) l)
        (K.mul (CFLGlobal.beta K M ι h ν Es) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (u 0 r) (u 0 r))) l))))
    (hY : Le K O.toCone (K.mul (K.mul (K.mul (K.add (K.add K.one K.one) K.one) (K.add (K.add K.one K.one) K.one)) (TriClose.Cf K ι)) (K.mul (K.add (lsum K (fun r => dot3 K (u 0 r) (u 0 r)) l)
        (K.mul (CFLGlobal.beta K M ι h ν Es) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (u 0 r) (u 0 r))) l))) Y))
      (K.mul (K.mul ν ν) (K.mul ν ν)))
    (hc0 : K.mul (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one)) ν ≠ K.zero)
    (hZ0 : Le K O.toCone (TriSum.Zf K l (wt K kz) u 0) Y) :
    ∀ t, Le K O.toCone (TriSum.Zf K l (wt K kz) u t) (K.mul (K.add (K.add K.one K.one) K.one) Y) := by
  have n1 := RatModel.nn_one' K O.toCone
  have n2 : O.nn (K.add K.one K.one) := O.nn_add _ _ n1 n1
  have n3 : O.nn (K.add (K.add K.one K.one) K.one) := O.nn_add _ _ n2 n1
  have hb := TriExplicit.budget_explicit K O ν h κ Y _ (TriClose.Cf K ι) (castN K T) hν hν0 hYn (TriClose.cf_nn K O ι)
    hκν hq hY
  have nc2 : O.nn (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one)) := O.nn_mul _ _ (O.nn_add _ _ (O.nn_sq ν) (O.nn_sq ν)) n2
  have nk : O.nn (K.add κ κ) := O.nn_add _ _ hκ hκ
  have hbud0 := le_trans' K O.toCone _ _ _
    (le_add' K O.toCone _ _ _ _
      (le_add' K O.toCone _ _ _ _
        (le_mul_nn K O.toCone _ _ _ nc2 (le_mul_nn K O.toCone _ _ _ hν hZ0))
        (le_mul_nn K O.toCone _ _ _ nk (le_mul_nn K O.toCone _ _ _ (O.nn_mul _ _ (O.nn_sq ν) (O.nn_sq ν)) hZ0)))
      (le_refl' K O.toCone _)) hb
  have hloc : ∀ t, t ≤ T → Le K O.toCone (TriSum.Zf K l (wt K kz) u t) (K.mul (K.add (K.add K.one K.one) K.one) Y) := fun t ht => by
    have z := TriJoint.cfl_atP K O inv mul_inv h10 l kz hd h1 ι u N M hM1 hM h ν κ hh hν hs hP hcfl 0 T
      (K.mul (K.add (K.add K.one K.one) K.one) Y) (O.nn_mul _ _ n3 hYn) hc0 hbud0 t ht
    rw [Nat.zero_add] at z
    exact z
  exact TriCover.cover K O (TriSum.Zf K l (wt K kz) u) _ T hloc
    (TriExplicit.eventual_explicit K O inv mul_inv h10 l kz hd h1 ι u N M hM1 hM h ν κ hh hν hs hP hcfl hκ Es Y hEs hYn hν0 hκν hneut hcflE h0 T hcT0 hBY hq hY hc0)

end Gen

end TriModerate

#print axioms TriModerate.moderate_global
