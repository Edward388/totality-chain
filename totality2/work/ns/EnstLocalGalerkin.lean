/-
  ns/EnstLocalGalerkin.lean — T37 cycle 997 (goal G648, piece d): N-uniform local-in-time enstrophy bound for the
  implicit-viscosity Fourier–Galerkin scheme of 3D Navier–Stokes with arbitrary (large) data, over an ordered field.
  Scheme (1 + hν|k_r|²) a^{t+1}_r = a^t_r + h N^t_r with Σ_r|N^t_r|² ≤ Σ_r|Nl_r(a^t, a^t)|² (e.g. the Leray-projected
  Galerkin force). For a cutoff R ≤ M, T = t₀ + 1, a level Zb ≥ 0 with c₂Zb ≤ ν² and Q_0 + n·h·c₁Zb² ≤ νZb, where
    c₁ = 2ι²((2R+1)³ + 135/(R+1)),   c₂ = 2ι²((2R+1)³/T² + 135/(R+1)),
  every t ≤ n has Q_t ≤ Q_0 + t·h·c₁Zb² and Z_t ≤ Zb (local_galerkin). The constants do not depend on the number of
  modes: given Q_0, pick Zb = 2Q_0/ν, then R and T so that c₂Zb ≤ ν², and the time n·h ≤ Q_0/(c₁Zb²).

  Lean 4 core plus ns/ForceTwoScale, ns/EnstLocal, ns/EnstStep, ns/EnstGalerkin.
-/
import ns.ForceTwoScale
import ns.EnstLocal

namespace EnstLocalGalerkin
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGlobal EnstGalerkin ForceTwoScale EnstLocal LatticeSum

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

def C1 (Rc : Nat) : R := K.add (K.mul (castN K (cube Rc)) K.one) (K.mul (castN K 135) (iv K inv (Rc + 1)))
def C2 (Rc t0 : Nat) : R := K.add (K.mul (castN K (cube Rc)) (K.mul (inv (castN K (t0 + 1))) (inv (castN K (t0 + 1)))))
  (K.mul (castN K 135) (iv K inv (Rc + 1)))
def cc (ι C : R) : R := K.mul (K.mul (K.add K.one K.one) (K.mul ι ι)) C

include mul_inv h10 in
theorem local_galerkin (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (Rc t0 : Nat) (hRM : Rc ≤ M)
    (ι h ν Zb : R) (hh : O.nn h) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (hZb : O.nn Zb)
    (a N : Nat → I → V3 R)
    (hN : ∀ t, Le K O.toCone (lsum K (fun r => dot3 K (N t r) (N t r)) l)
      (lsum K (fun r => dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)) l))
    (hs : ∀ t r, Step K h ν (wt K kz r) (a (t + 1) r) (a t r) (N t r))
    (choice : Le K O.toCone (K.mul (cc K ι (C2 K inv Rc t0)) Zb) (K.mul ν ν)) (n : Nat)
    (budget : Le K O.toCone (K.add (Q K ν h (Zs K l kz a) (As K l kz a) 0)
      (K.mul (castN K n) (K.mul h (K.mul (cc K ι (C1 K inv Rc)) (K.mul Zb Zb))))) (K.mul ν Zb))
    (t : Nat) (ht : t ≤ n) :
    Le K O.toCone (Q K ν h (Zs K l kz a) (As K l kz a) t)
      (K.add (Q K ν h (Zs K l kz a) (As K l kz a) 0) (K.mul (castN K t) (K.mul h (K.mul (cc K ι (C1 K inv Rc)) (K.mul Zb Zb))))) := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have hZ : ∀ t, O.nn (Zs K l kz a t) := fun t =>
    lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (hw r) (dot3_nn K O.toCone _)) l
  have hA : ∀ t, O.nn (As K l kz a t) := fun t =>
    lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (O.nn_sq _) (dot3_nn K O.toCone _)) l
  have hiv : O.nn (iv K inv (Rc + 1)) := iv_nn K O inv mul_inv h10 Rc
  have two : O.nn (K.add K.one K.one) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  have hc1 : O.nn (cc K ι (C1 K inv Rc)) := O.nn_mul _ _ (O.nn_mul _ _ two (O.nn_sq ι))
    (O.nn_add _ _ (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) (RatModel.nn_one' K O.toCone))
      (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) hiv))
  have hc2 : O.nn (cc K ι (C2 K inv Rc t0)) := O.nn_mul _ _ (O.nn_mul _ _ two (O.nn_sq ι))
    (O.nn_add _ _ (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) (O.nn_sq _))
      (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) hiv))
  refine local_bound K O ν h _ _ Zb (Zs K l kz a) (As K l kz a) hν hν0 hh hc1 hc2 hZb hZ hA ?_ choice n budget t ht
  intro s
  have st := enst_step K O.toCone l h ν hh hν (wt K kz) hw (a (s + 1)) (a s) (N s) (hs s)
  have ts := two_scale K O inv mul_inv h10 l kz hd h1 M hM Rc t0 hRM ι (a s) (a s)
  have hb := le_mul_nn K O.toCone h _ _ hh (le_trans' K O.toCone _ _ _ (hN s) ts)
  have st2 := le_trans' K O.toCone _ _ _ st (le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone _) hb)
  refine le_trans' K O.toCone _ _ _ st2 ⟨K.zero, O.nn_zero, ?_⟩
  show K.add (K.add (K.mul ν (Zs K l kz a s)) (K.mul h (K.add
      (K.mul (K.add K.one K.one) (K.mul (K.mul ι ι) (K.mul (Zs K l kz a s) (K.mul (C1 K inv Rc) (Zs K l kz a s)))))
      (K.mul (K.add K.one K.one) (K.mul (K.mul ι ι) (K.mul (As K l kz a s) (K.mul (C2 K inv Rc t0) (Zs K l kz a s)))))))) K.zero
    = K.add (K.mul ν (Zs K l kz a s)) (K.mul h (K.add (K.mul (K.mul (K.mul (K.add K.one K.one) (K.mul ι ι)) (C1 K inv Rc))
        (K.mul (Zs K l kz a s) (Zs K l kz a s)))
      (K.mul (K.mul (K.mul (K.add K.one K.one) (K.mul ι ι)) (C2 K inv Rc t0)) (K.mul (As K l kz a s) (Zs K l kz a s)))))
  lib_ring

end Gen

end EnstLocalGalerkin

#print axioms EnstLocalGalerkin.local_galerkin
