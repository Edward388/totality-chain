/-
  ns/CNEventual.lean — T37 goal s6g (CN, every datum): eventual entry into the small-data regime for the projected
  Crank–Nicolson Fourier–Galerkin scheme of 3D Navier–Stokes on integer modes, a discrete form of Leray's eventual
  regularity. For a divergence-free datum, a marking s of the large steps for D_t = Z(a_t + a_{t+1}), a level λ with
  hνλm > E(a_0) and 135ι²·8cλ ≤ ν², if the endpoint is controlled by the midpoint, Z(a_{t+1}) ≤ c·Z(a_t + a_{t+1}),
  and the steps follow the small branch Z(a_{t+1}) ≤ 3Z(a_t), then every window [A, A + m) contains an i after
  which the enstrophy stays ≤ cλ forever:
    cn_eventual   ∃ i < m, ∀ u, Z(a_{A+i+1+u}) ≤ cλ
  (CN3DReturn on the run, then CNSmallBranch on the shifted run.)

  Lean 4 core plus ns/CN3DReturn, ns/CNSmallBranch. Proofs by hand.
-/
import ns.CN3DReturn
import ns.CNSmallBranch

namespace CNEventual
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGlobal EnstGalerkin LerayProj PlanarCN CNYoung CNSmall
  CNSmallData CNSmallBranch CN3DGlobal CN3DDissip

section Ord
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

def E8 (x : R) : R := K.add (K.add (K.add x x) (K.add x x)) (K.add (K.add x x) (K.add x x))

theorem e8_le (x y : R) (h : Le K O.toCone x y) : Le K O.toCone (E8 K x) (E8 K y) :=
  le_add' K O.toCone _ _ _ _
    (le_add' K O.toCone _ _ _ _ (le_add' K O.toCone _ _ _ _ h h) (le_add' K O.toCone _ _ _ _ h h))
    (le_add' K O.toCone _ _ _ _ (le_add' K O.toCone _ _ _ _ h h) (le_add' K O.toCone _ _ _ _ h h))

include mul_inv h10 in
/-- **Eventual small-data regime for the 3D CN scheme, every divergence-free datum.** -/
theorem cn_eventual (l : List I) (kz : I → TriadSparse.Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1)
    (ι h ν : R) (hh : O.nn h) (hν : O.nn ν) (hν2 : K.add ν ν ≠ K.zero) (κ : I → R) (a : Nat → I → V3 R)
    (hκ : ∀ r, K.mul (dot3 K (kv K kz r) (kv K kz r)) (κ r) = K.one) (hκn : ∀ r, O.nn (κ r))
    (h0 : ∀ r, dot3 K (kv K kz r) (a 0 r) = K.zero) (h2 : ∀ x : R, K.add x x = K.zero → x = K.zero)
    (st : ∀ t r, StepV K h ν (wt K kz r) (a (t + 1) r) (a t r) (proj K (κ r) (kv K kz r)
      (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (fun p => add3 K (a (t + 1) p) (a t p))
        (fun p => add3 K (a (t + 1) p) (a t p)) r)))
    (br : ∀ t, Le K O.toCone (Zv K l kz (a (t + 1)))
      (K.add (K.add (Zv K l kz (a t)) (Zv K l kz (a t))) (Zv K l kz (a t))))
    (c : R) (hc : ∀ t, Le K O.toCone (Zv K l kz (a (t + 1))) (K.mul c (Zv K l kz (fun p => add3 K (a (t + 1) p) (a t p)))))
    (hcn : O.nn c)
    (s : Nat → Bool) (lam : R)
    (hs : ∀ t, s t = true → Le K O.toCone lam (CN3DDissip.D K l (wt K kz) (a t) (a (t + 1))))
    (hf : ∀ t, s t = false → Le K O.toCone (CN3DDissip.D K l (wt K kz) (a t) (a (t + 1))) lam)
    (A m : Nat) (hgap : ¬ Le K O.toCone (K.mul (K.mul h ν) (K.mul lam (castN K m))) (CN3DGlobal.E K l (a 0)))
    (hlam : Le K O.toCone (K.mul (K.mul (castN K 135) (K.mul ι ι)) (E8 K (K.mul c lam))) (K.mul ν ν)) :
    ∃ i, i < m ∧ ∀ u, Le K O.toCone (Zv K l kz (a (A + i + 1 + u))) (K.mul c lam) :=
  match CN3DReturn.cn3d_return K O h10 l (TriadSparse.delta K kz) ι h ν (kv K kz) κ (wt K kz) a
      (fun r => d3nn K O.toCone (kv K kz r)) hh hν hκ h0 (fun p q r => tri_int K kz p q r)
      (fun p q r => sym_int K kz p q r) h2 st s lam hs hf A m hgap with
  | ⟨i, hi, hD⟩ => by
    have z0 : Le K O.toCone (Zv K l kz (a (A + i + 1))) (K.mul c lam) :=
      le_trans' K O.toCone _ _ _ (hc (A + i)) (le_mul_nn K O.toCone c _ _ hcn hD)
    have cn : O.nn (K.mul (castN K 135) (K.mul ι ι)) := O.nn_mul _ _ (RatModel.nn_cast K O.toCone 135) (O.nn_sq ι)
    have sm0 : Le K O.toCone (K.mul (K.mul (castN K 135) (K.mul ι ι)) (E8 K (Zv K l kz (a (A + i + 1))))) (K.mul ν ν) :=
      le_trans' K O.toCone _ _ _ (le_mul_nn K O.toCone _ _ _ cn (e8_le K O _ _ z0)) hlam
    refine ⟨i, hi, fun u => le_trans' K O.toCone _ _ _ ?_ z0⟩
    exact cn_small_branch K O inv mul_inv h10 l kz hd h1 M hM ι h ν hh hν hν2 κ (fun u => a (A + i + 1 + u)) hκ hκn
      (fun u => st (A + i + 1 + u)) (fun u => br (A + i + 1 + u)) sm0 u

end Ord
end CNEventual

#print axioms CNEventual.e8_le
#print axioms CNEventual.cn_eventual
