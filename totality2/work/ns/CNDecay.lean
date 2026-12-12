/-
  ns/CNDecay.lean — T37 goal s6g (CN small data, piece 7): integrated midpoint enstrophy for the projected
  Crank–Nicolson Fourier–Galerkin scheme of 3D Navier–Stokes on integer modes, truncation-uniform. Since |k|² ≥ 1,
  Z(b) ≤ A(b) (Poincaré on integer modes), and CNPalin gives
      hν² Σ_{t<T} Z(a_t + a_{t+1}) ≤ 4ν Z(a_0)
  under the midpoint smallness with margin: the doubled midpoint enstrophy is summable in time.
    z_le_a     Z(b) ≤ A(b)
    cn_decay   the statement

  Lean 4 core plus ns/CNPalin, ns/CFLDecayG (wt_ge_one), ns/Dyadic (sumN_le). Proofs by hand.
-/
import ns.CNPalin
import ns.CFLDecayG
import ns.Dyadic

namespace CNDecay
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGlobal EnstGalerkin LerayProj PlanarCN CNYoung CNSmall CNPalin

section Ord
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

theorem z_le_a (l : List I) (kz : I → TriadSparse.Mode) (h1 : ∀ p, 1 ≤ nrm (kz p)) (b : I → V3 R) :
    Le K O.toCone (Zv K l kz b) (Av K l kz b) := by
  apply lsum_le2 K O.toCone
  intro r
  have q : Le K O.toCone (K.mul K.one (K.mul (wt K kz r) (dot3 K (b r) (b r))))
      (K.mul (wt K kz r) (K.mul (wt K kz r) (dot3 K (b r) (b r)))) :=
    le_mul_right' K O.toCone (CFLDecayG.wt_ge_one K O kz r (h1 r))
    (O.nn_mul _ _ (d3nn K O.toCone (kv K kz r)) (d3nn K O.toCone (b r)))
  have e : K.mul K.one (K.mul (wt K kz r) (dot3 K (b r) (b r))) = K.mul (wt K kz r) (dot3 K (b r) (b r)) := by
    generalize K.mul (wt K kz r) (dot3 K (b r) (b r)) = x
    lib_ring
  rw [e] at q
  exact q

include mul_inv h10 in
/-- **Summable midpoint enstrophy for the 3D CN scheme** (small midpoints with margin). -/
theorem cn_decay (l : List I) (kz : I → TriadSparse.Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1)
    (ι h ν : R) (hh : O.nn h) (hν : O.nn ν) (κ : I → R) (a : Nat → I → V3 R)
    (hκ : ∀ r, K.mul (dot3 K (kv K kz r) (kv K kz r)) (κ r) = K.one) (hκn : ∀ r, O.nn (κ r))
    (st : ∀ t r, StepV K h ν (wt K kz r) (a (t + 1) r) (a t r) (proj K (κ r) (kv K kz r)
      (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (fun p => add3 K (a (t + 1) p) (a t p))
        (fun p => add3 K (a (t + 1) p) (a t p)) r)))
    (sm : ∀ t, Le K O.toCone (K.add (K.mul (K.mul (castN K 135) (K.mul ι ι)) (Zv K l kz (fun p => add3 K (a (t + 1) p) (a t p))))
      (K.mul (K.mul (castN K 135) (K.mul ι ι)) (Zv K l kz (fun p => add3 K (a (t + 1) p) (a t p))))) (K.mul ν ν)) (T : Nat) :
    Le K O.toCone (K.mul (K.mul h (K.mul ν ν)) (sumN K (fun t => Zv K l kz (fun p => add3 K (a (t + 1) p) (a t p))) T))
      (K.mul (K.add (K.add ν ν) (K.add ν ν)) (Zv K l kz (a 0))) :=
  le_trans' K O.toCone _ _ _
    (le_mul_nn K O.toCone _ _ _ (O.nn_mul _ _ hh (O.nn_sq ν))
      (Dyadic.sumN_le K O _ _ (fun t => z_le_a K O l kz h1 (fun p => add3 K (a (t + 1) p) (a t p))) T))
    (palin_sum K O inv mul_inv h10 l kz hd h1 M hM ι h ν hh hν κ a hκ hκn st sm T)

end Ord
end CNDecay

#print axioms CNDecay.z_le_a
#print axioms CNDecay.cn_decay
