/-
  ns/EnstBound.lean — T37 cycle 985 (goal G643, last part): the enstrophy bound in closed form, for every step size.
  For the Leray-projected implicit-viscosity Galerkin scheme (EnstProj.enst_proj), with c = 135ι²:
    c·(Z_0 + hν A_0) ≤ ν²   ⇒   Z_t ≤ Z_0 + hν A_0   for every t,
  uniformly in the truncation; as h → 0 (H² data, A_0 fixed) the condition becomes 135ι² Z_0 < ν² and the bound
  Z_t ≤ Z_0 + o(1) — the discrete form of the classical small-enstrophy global bound in 3D.

  Lean 4 core plus ns/EnstProj, ns/EnstGlobal (le_of_mul_le).
-/
import ns.EnstProj

namespace EnstBound
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGlobal EnstGalerkin LerayProj EnstProj

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
theorem enst_bound (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1)
    (ι h ν : R) (hh : O.nn h) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (a : Nat → I → V3 R)
    (κ : I → R) (hκn : ∀ r, O.nn (κ r)) (hκ : ∀ r, K.mul (dot3 K (kv K kz r) (kv K kz r)) (κ r) = K.one)
    (hs : ∀ t r, Step K h ν (wt K kz r) (a (t + 1) r) (a t r)
      (proj K (κ r) (kv K kz r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)))
    (small : Le K O.toCone (K.mul (K.mul (castN K 135) (K.mul ι ι))
      (K.add (Zs K l kz a 0) (K.mul (K.mul h ν) (As K l kz a 0)))) (K.mul ν ν))
    (t : Nat) :
    Le K O.toCone (Zs K l kz a t) (K.add (Zs K l kz a 0) (K.mul (K.mul h ν) (As K l kz a 0))) := by
  have hQ0 : Q K ν h (Zs K l kz a) (As K l kz a) 0 = K.mul ν (K.add (Zs K l kz a 0) (K.mul (K.mul h ν) (As K l kz a 0))) := by
    show K.add (K.mul ν (Zs K l kz a 0)) (K.mul (K.mul h (K.mul ν ν)) (As K l kz a 0)) = _
    lib_ring
  have sm : Le K O.toCone (K.mul (K.mul (castN K 135) (K.mul ι ι)) (Q K ν h (Zs K l kz a) (As K l kz a) 0))
      (K.mul ν (K.mul ν ν)) := by
    rw [hQ0]
    have m := le_mul_nn K O.toCone ν _ _ hν small
    have e : K.mul ν (K.mul (K.mul (castN K 135) (K.mul ι ι)) (K.add (Zs K l kz a 0) (K.mul (K.mul h ν) (As K l kz a 0))))
        = K.mul (K.mul (castN K 135) (K.mul ι ι)) (K.mul ν (K.add (Zs K l kz a 0) (K.mul (K.mul h ν) (As K l kz a 0)))) := by
      lib_ring
    rw [e] at m; exact m
  have q := enst_proj K O inv mul_inv h10 l kz hd h1 M hM ι h ν hh hν hν0 a κ hκn hκ hs sm t
  rw [hQ0] at q
  have hA : O.nn (As K l kz a t) :=
    lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (O.nn_sq _) (dot3_nn K O.toCone _)) l
  have hz : Le K O.toCone (K.mul ν (Zs K l kz a t)) (Q K ν h (Zs K l kz a) (As K l kz a) t) :=
    ⟨K.mul (K.mul h (K.mul ν ν)) (As K l kz a t), O.nn_mul _ _ (O.nn_mul _ _ hh (O.nn_sq ν)) hA, rfl⟩
  exact le_of_mul_le K O ν _ _ hν hν0 (le_trans' K O.toCone _ _ _ hz q)

end Gen

end EnstBound

#print axioms EnstBound.enst_bound
