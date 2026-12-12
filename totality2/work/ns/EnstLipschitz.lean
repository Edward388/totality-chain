/-
  ns/EnstLipschitz.lean — T37 cycle 1035 (goal G671, piece d — done): continuous dependence of the implicit-viscosity
  Fourier–Galerkin scheme in the enstrophy norm, with factors independent of the truncation, over an ordered field.
  Two solutions a, b (forces N^a, N^b with Σ|N^a_t − N^b_t|² ≤ Σ|Nl(a_t,a_t) − Nl(b_t,b_t)|², e.g. Leray-projected),
  d_t = a_t − b_t, Qd_t = νZ(d_t) + hν²A(d_t). With
    α_t = 2·2ι²C₁·Z(a_t) + 2ι²·135·A(b_t),   β_t = 2·2ι²C₂·Z(a_t)  and  β_t ≤ ν² (cutoffs, Z(a_t) ≤ Zb),
  for every T:
    lipschitz   ν^T · Qd_T ≤ Π_{t<T}(ν + hα_t) · Qd_0.
  (EnstDiff.step_sub + EnstStep.enst_step + ForceDiff.force_diff + EnstGronwall.diff_gronwall.)

  Lean 4 core plus ns/ForceDiff, ns/EnstGronwall, ns/EnstGalerkin.
-/
import ns.ForceDiff
import ns.EnstGronwall

namespace EnstLipschitz
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGlobal EnstGalerkin ForceTwoScale ForceBilin EnstDiff
  ForceDiff EnstGronwall LatticeSum

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

def C1 (Rc : Nat) : R := K.add (K.mul (castN K (cube Rc)) K.one) (K.mul (castN K 135) (iv K inv (Rc + 1)))
def C2 (Rc t0 : Nat) : R := K.add (K.mul (castN K (cube Rc)) (K.mul (inv (castN K (t0 + 1))) (inv (castN K (t0 + 1)))))
  (K.mul (castN K 135) (iv K inv (Rc + 1)))
def two : R := K.add K.one K.one

def dS (a b : Nat → I → V3 R) (t : Nat) (p : I) : V3 R := dF K (a t) (b t) p

include mul_inv h10 in
theorem lipschitz (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (Rc t0 : Nat) (hRM : Rc ≤ M)
    (ι h ν : R) (hh : O.nn h) (hν : O.nn ν) (a b Na Nb : Nat → I → V3 R)
    (hN : ∀ t, Le K O.toCone (lsum K (fun r => dot3 K (sub3 K (Na t r) (Nb t r)) (sub3 K (Na t r) (Nb t r))) l)
      (lsum K (fun r => dot3 K (sub3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)
          (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (b t) (b t) r))
        (sub3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)
          (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (b t) (b t) r))) l))
    (ha : ∀ t r, Step K h ν (wt K kz r) (a (t + 1) r) (a t r) (Na t r))
    (hb : ∀ t r, Step K h ν (wt K kz r) (b (t + 1) r) (b t r) (Nb t r))
    (hβ : ∀ t, Le K O.toCone (K.mul (two K) (K.mul (K.mul (two K) (K.mul ι ι)) (K.mul (C2 K inv Rc t0) (Zs K l kz a t))))
      (K.mul ν ν))
    (T : Nat) :
    Le K O.toCone (K.mul (pwr K ν T) (Q K ν h (Zs K l kz (dS K a b)) (As K l kz (dS K a b)) T))
      (K.mul (prodN K (fun t => K.add ν (K.mul h
          (K.add (K.mul (two K) (K.mul (K.mul (two K) (K.mul ι ι)) (K.mul (C1 K inv Rc) (Zs K l kz a t))))
            (K.mul (two K) (K.mul (K.mul ι ι) (K.mul (castN K 135) (As K l kz b t))))))) T)
        (Q K ν h (Zs K l kz (dS K a b)) (As K l kz (dS K a b)) 0)) := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have hZn : ∀ (u : Nat → I → V3 R) t, O.nn (Zs K l kz u t) := fun u t =>
    lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (hw r) (dot3_nn K O.toCone _)) l
  have hAn : ∀ (u : Nat → I → V3 R) t, O.nn (As K l kz u t) := fun u t =>
    lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (O.nn_sq _) (dot3_nn K O.toCone _)) l
  have hiv : O.nn (iv K inv (Rc + 1)) := iv_nn K O inv mul_inv h10 Rc
  have n2 : O.nn (two K) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  have nC1 : O.nn (C1 K inv Rc) := O.nn_add _ _ (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) (RatModel.nn_one' K O.toCone))
    (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) hiv)
  refine diff_gronwall K O ν h _ _ _ _ hν hh (hAn (dS K a b)) (fun t => O.nn_add _ _
    (O.nn_mul _ _ n2 (O.nn_mul _ _ (O.nn_mul _ _ n2 (O.nn_sq ι)) (O.nn_mul _ _ nC1 (hZn a t))))
    (O.nn_mul _ _ n2 (O.nn_mul _ _ (O.nn_sq ι) (O.nn_mul _ _ (RatModel.nn_cast K O.toCone 135) (hAn b t))))) hβ ?_ T
  intro s
  have st := enst_step K O.toCone l h ν hh hν (wt K kz) hw (dS K a b (s + 1)) (dS K a b s)
    (fun r => sub3 K (Na s r) (Nb s r)) (fun r => step_sub K h ν (wt K kz r) _ _ _ _ _ _ (ha s r) (hb s r))
  have fd := force_diff K O inv mul_inv h10 l kz hd h1 M hM Rc t0 hRM ι (a s) (b s)
  have hb2 := le_mul_nn K O.toCone h _ _ hh (le_trans' K O.toCone _ _ _ (hN s) fd)
  have st2 := le_trans' K O.toCone _ _ _ st (le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone _) hb2)
  refine le_trans' K O.toCone _ _ _ st2 ⟨K.zero, O.nn_zero, ?_⟩
  show K.add (K.add (K.mul ν (Zs K l kz (dS K a b) s)) (K.mul h (K.add
      (K.mul (two K) (K.add
        (K.mul (two K) (K.mul (K.mul ι ι) (K.mul (Zs K l kz (dS K a b) s) (K.mul (C1 K inv Rc) (Zs K l kz a s)))))
        (K.mul (two K) (K.mul (K.mul ι ι) (K.mul (As K l kz (dS K a b) s) (K.mul (C2 K inv Rc t0) (Zs K l kz a s)))))))
      (K.mul (two K) (K.mul (K.mul ι ι) (K.mul (As K l kz b s) (K.mul (castN K 135) (Zs K l kz (dS K a b) s)))))))) K.zero
    = K.add (K.mul ν (Zs K l kz (dS K a b) s)) (K.mul h (K.add
      (K.mul (K.add (K.mul (two K) (K.mul (K.mul (two K) (K.mul ι ι)) (K.mul (C1 K inv Rc) (Zs K l kz a s))))
          (K.mul (two K) (K.mul (K.mul ι ι) (K.mul (castN K 135) (As K l kz b s))))) (Zs K l kz (dS K a b) s))
      (K.mul (K.mul (two K) (K.mul (K.mul (two K) (K.mul ι ι)) (K.mul (C2 K inv Rc t0) (Zs K l kz a s))))
        (As K l kz (dS K a b) s))))
  lib_ring

end Gen

end EnstLipschitz

#print axioms EnstLipschitz.lipschitz
