/-
  ns/EnstGalerkin.lean — T37 cycle 979 (goal G638, piece e): global small-data enstrophy bound for the Fourier–Galerkin
  scheme of 3D Navier–Stokes with implicit viscosity, uniform in the truncation, over an ordered field.
  Modes: integer kz_p (nonzero, distinct on the mode list l), ring wave vectors k_p = kvec(kz_p), w_p = |k_p|².
  Scheme: (1 + hν w_r) a^{t+1}_r = a^t_r + h N_r(a^t),  N = Galerkin force Nl with the triad indicator
  [kz_p + kz_q + kz_r = 0] and coupling ι. With Z_t = Σ w|a^t|², A_t = Σ w²|a^t|², Q_t = νZ_t + hν²A_t, c = 135ι²:
    enst_global   c·Q_0 ≤ ν³  ⇒  Q_t ≤ Q_0 for every t
  (so Z_t ≤ Q_0/ν for all time; the constant 135 and the smallness condition do not depend on the number of modes).

  Lean 4 core plus ns/ForceUniform, ns/NormCompare, ns/EnstStep, ns/EnstGlobal.
-/
import ns.ForceUniform
import ns.NormCompare
import ns.EnstStep
import ns.EnstGlobal

namespace EnstGalerkin
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGlobal

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

def kv (kz : I → Mode) (p : I) : V3 R := kvec K (kz p)
def wt (kz : I → Mode) (p : I) : R := dot3 K (kv K kz p) (kv K kz p)
def Zs (l : List I) (kz : I → Mode) (a : Nat → I → V3 R) (t : Nat) : R :=
  lsum K (fun r => K.mul (wt K kz r) (dot3 K (a t r) (a t r))) l
def As (l : List I) (kz : I → Mode) (a : Nat → I → V3 R) (t : Nat) : R :=
  lsum K (fun r => K.mul (K.mul (wt K kz r) (wt K kz r)) (dot3 K (a t r) (a t r))) l

include mul_inv h10 in
theorem enst_global (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1)
    (ι h ν : R) (hh : O.nn h) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (a : Nat → I → V3 R)
    (hs : ∀ t r, Step K h ν (wt K kz r) (a (t + 1) r) (a t r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r))
    (small : Le K O.toCone (K.mul (K.mul (castN K 135) (K.mul ι ι)) (Q K ν h (Zs K l kz a) (As K l kz a) 0)) (K.mul ν (K.mul ν ν)))
    (t : Nat) :
    Le K O.toCone (Q K ν h (Zs K l kz a) (As K l kz a) t) (Q K ν h (Zs K l kz a) (As K l kz a) 0) := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have hZ : ∀ t, O.nn (Zs K l kz a t) := fun t =>
    lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (hw r) (dot3_nn K O.toCone _)) l
  have hA : ∀ t, O.nn (As K l kz a t) := fun t =>
    lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (O.nn_sq _) (dot3_nn K O.toCone _)) l
  have hc : O.nn (K.mul (castN K 135) (K.mul ι ι)) := O.nn_mul _ _ (RatModel.nn_cast K O.toCone 135) (O.nn_sq ι)
  refine q_le K O ν h _ (Zs K l kz a) (As K l kz a) hν hν0 hh hc hZ hA ?_ small t
  intro s
  -- one step: νZ' + hν²A' ≤ νZ + hB
  have st := enst_step K O.toCone l h ν hh hν (wt K kz) hw (a (s + 1)) (a s) _ (hs s)
  -- B ≤ ι² H (135 Z),  H ≤ A
  have fu := force_uniform K O inv mul_inv h10 l kz hd h1 M hM ι (kv K kz) (a s) (a s)
  have hH : Le K O.toCone (lsum K (fun p => K.mul (K.mul (mu K kz p) (mu K kz p)) (dot3 K (a s p) (a s p))) l)
      (As K l kz a s) :=
    lsum_le K O.toCone _ _ (fun p => le_mul_right' K O.toCone (nrm4_le K O.toCone (kz p)) (dot3_nn K O.toCone _)) l
  have hZn := hZ s
  have hb : Le K O.toCone (lsum K (fun r => dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a s) (a s) r)
      (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a s) (a s) r)) l)
      (K.mul (K.mul (castN K 135) (K.mul ι ι)) (K.mul (As K l kz a s) (Zs K l kz a s))) := by
    have m1 := le_mul_right' K O.toCone hH (O.nn_mul _ _ (RatModel.nn_cast K O.toCone 135) hZn)
    have m2 := le_mul_nn K O.toCone (K.mul ι ι) _ _ (O.nn_sq ι) m1
    have t2 := le_trans' K O.toCone _ _ _ fu m2
    have e : K.mul (K.mul ι ι) (K.mul (As K l kz a s) (K.mul (castN K 135) (Zs K l kz a s)))
        = K.mul (K.mul (castN K 135) (K.mul ι ι)) (K.mul (As K l kz a s) (Zs K l kz a s)) := by lib_ring
    rw [e] at t2
    exact t2
  have hb2 := le_mul_nn K O.toCone h _ _ hh hb
  have st2 := le_trans' K O.toCone _ _ _ st (le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone _) hb2)
  have e2 : K.mul h (K.mul (K.mul (castN K 135) (K.mul ι ι)) (K.mul (As K l kz a s) (Zs K l kz a s)))
      = K.mul (K.mul h (K.mul (castN K 135) (K.mul ι ι))) (K.mul (As K l kz a s) (Zs K l kz a s)) := by lib_ring
  rw [e2] at st2
  exact st2

end Gen

end EnstGalerkin

#print axioms EnstGalerkin.enst_global
