/-
  ns/TriExplicit.lean — T37 (goal G859c2-s3s): an explicit choice in ns/TriGlobal. With κν ≤ 1, a time T with
  hν·T·Y ≤ B ≤ hν(T + 1)·Y (B = E_0 + β·Z_0) and 9·Cf·B·Y ≤ ν⁴, the CFL budget holds with Zb = 3Y and Nw = T, so
  Z_t ≤ 3Y for every t ≥ T + 1, uniform in the truncation, over an ordered field (Leray's eventual bound with explicit
  constants: Y ~ ν⁴/(9·Cf·B), time hT ~ B/(νY)).
    budget_explicit, eventual_explicit
  Lean 4 core plus ns/TriGlobal.
-/
import ns.TriGlobal

namespace TriExplicit
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ModeCount CubeCount
  ForceUniform NormCompare EnstGalerkin LatticeSum AsumCubic EnstStep EnstGlobal BadCount

section Ring
variable {R : Type} (K : CRing R) (O : OrdR K)

/-- **The explicit budget: with κν ≤ 1, hν·T·Y ≤ B and 9·Cf·B·Y ≤ ν⁴, the CFL budget of ns/TriLocal holds with
Zb = 3Y and Nw = T.** -/
theorem budget_explicit (ν h κ Y B Cf t : R) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (hY : O.nn Y)
    (hCf : O.nn Cf)
    (hκν : Le K O.toCone (K.mul κ ν) K.one)
    (hq : Le K O.toCone (K.mul (K.mul (K.mul h ν) t) Y) B)
    (h9 : Le K O.toCone (K.mul (K.mul (K.mul (K.add (K.add K.one K.one) K.one) (K.add (K.add K.one K.one) K.one)) Cf) (K.mul B Y)) (K.mul (K.mul ν ν) (K.mul ν ν))) :
    Le K O.toCone
      (K.add (K.add (K.mul (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one)) (K.mul ν Y))
          (K.mul (K.add κ κ) (K.mul (K.mul (K.mul ν ν) (K.mul ν ν)) Y)))
        (K.mul (K.mul (K.add h h) Cf) (K.mul t (K.mul (K.mul (K.add (K.add K.one K.one) K.one) Y) (K.mul (K.mul (K.add (K.add K.one K.one) K.one) Y) (K.mul (K.add (K.add K.one K.one) K.one) Y))))))
      (K.mul (K.mul (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one)) ν) (K.mul (K.add (K.add K.one K.one) K.one) Y)) := by
  have n1 := RatModel.nn_one' K O.toCone
  have n3 : O.nn (K.add (K.add K.one K.one) K.one) := O.nn_add _ _ (O.nn_add _ _ n1 n1) n1
  have n9CfY : O.nn (K.mul (K.mul (K.mul (K.add (K.add K.one K.one) K.one) (K.add (K.add K.one K.one) K.one)) Cf) Y) := O.nn_mul _ _ (O.nn_mul _ _ (O.nn_mul _ _ n3 n3) hCf) hY
  -- X = 9·h·Cf·t·Y² ≤ ν³
  have hX : Le K O.toCone (K.mul ν (K.mul (K.mul (K.mul (K.add (K.add K.one K.one) K.one) (K.add (K.add K.one K.one) K.one)) (K.mul (K.mul h Cf) t)) (K.mul Y Y)))
      (K.mul ν (K.mul (K.mul ν ν) ν)) :=
    le_trans' K O.toCone _ _ _
      (le_of_eq3 K O _ (K.mul (K.mul (K.mul (K.mul (K.add (K.add K.one K.one) K.one) (K.add (K.add K.one K.one) K.one)) Cf) Y) (K.mul (K.mul (K.mul h ν) t) Y)) (by lib_ring))
      (le_trans' K O.toCone _ _ _ (le_mul_nn K O.toCone _ _ _ n9CfY hq)
        (le_trans' K O.toCone _ _ _
          (le_of_eq3 K O _ (K.mul (K.mul (K.mul (K.add (K.add K.one K.one) K.one) (K.add (K.add K.one K.one) K.one)) Cf) (K.mul B Y)) (by lib_ring))
          (le_trans' K O.toCone _ _ _ h9 (le_of_eq3 K O _ _ (by lib_ring)))))
  have hX' := le_of_mul_le K O ν _ _ hν hν0 hX
  have n2ν3Y : O.nn (K.mul (K.mul (K.add K.one K.one) (K.mul (K.mul ν ν) ν)) Y) :=
    O.nn_mul _ _ (O.nn_mul _ _ (O.nn_add _ _ n1 n1) (O.nn_mul _ _ (O.nn_sq ν) hν)) hY
  have n6Y : O.nn (K.mul (K.add (K.add (K.add K.one K.one) K.one) (K.add (K.add K.one K.one) K.one)) Y) := O.nn_mul _ _ (O.nn_add _ _ n3 n3) hY
  have hB := le_mul_nn K O.toCone _ _ _ n2ν3Y hκν
  have hC := le_mul_nn K O.toCone _ _ _ n6Y hX'
  exact le_trans' K O.toCone _ _ _
    (le_of_eq3 K O _ (K.add (K.add (K.mul (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one)) (K.mul ν Y))
        (K.mul (K.mul (K.mul (K.add K.one K.one) (K.mul (K.mul ν ν) ν)) Y) (K.mul κ ν)))
        (K.mul (K.mul (K.add (K.add (K.add K.one K.one) K.one) (K.add (K.add K.one K.one) K.one)) Y) (K.mul (K.mul (K.mul (K.add (K.add K.one K.one) K.one) (K.add (K.add K.one K.one) K.one)) (K.mul (K.mul h Cf) t)) (K.mul Y Y)))) (by lib_ring))
    (le_trans' K O.toCone _ _ _ (le_add' K O.toCone _ _ _ _ (le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone _) hB) hC)
      (le_of_eq3 K O _ _ (by lib_ring)))

end Ring

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
/-- **Z_t ≤ 3Y for every t ≥ T + 1 with the explicit choice.** -/
theorem eventual_explicit (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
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
    (hc0 : K.mul (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one)) ν ≠ K.zero) :
    ∀ m, Le K O.toCone (TriSum.Zf K l (wt K kz) u (m + T + 1)) (K.mul (K.add (K.add K.one K.one) K.one) Y) := by
  have n1 := RatModel.nn_one' K O.toCone
  have n3 : O.nn (K.add (K.add K.one K.one) K.one) := O.nn_add _ _ (O.nn_add _ _ n1 n1) n1
  exact TriGlobal.eventual_global K O inv mul_inv h10 l kz hd h1 ι u N M hM1 hM h ν κ hh hν hs hP hcfl hκ Es Y hEs
    hneut hcflE h0 T T (Nat.le_refl T) (K.mul (K.add (K.add K.one K.one) K.one) Y) (O.nn_mul _ _ n3 hYn) hcT0 hBY hc0
    (budget_explicit K O ν h κ Y _ (TriClose.Cf K ι) (castN K T) hν hν0 hYn (TriClose.cf_nn K O ι)
      hκν hq hY)

end Gen

end TriExplicit

#print axioms TriExplicit.budget_explicit
#print axioms TriExplicit.eventual_explicit
