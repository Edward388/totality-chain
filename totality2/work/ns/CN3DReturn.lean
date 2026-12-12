/-
  ns/CN3DReturn.lean — T37 goal s6g, plan step (3) for the CN scheme: small midpoint-enstrophy steps come back in
  every time window, for every datum of the projected Crank–Nicolson Fourier–Galerkin scheme of 3D Navier–Stokes.
  With D_t = Σ_r w_r |a_{t+1,r} + a_{t,r}|² and s a marking of the large steps (s t = true ⇒ λ ≤ D_t,
  s t = false ⇒ D_t ≤ λ):
    shift_dissip  hν Σ_{i<m} D_{A+i} ≤ E(a_0) for every window start A (CN3DDissip on the shifted run, CN3DGlobal)
    cn3d_return   if not hνλm ≤ E(a_0), every window [A, A + m) contains a step with D ≤ λ
  This is ReturnCheb with the energy hypothesis proved for the scheme itself.

  Lean 4 core plus ns/CN3DDissip, ns/ReturnCheb. Proofs by hand.
-/
import ns.CN3DDissip
import ns.ReturnCheb

namespace CN3DReturn
open DetChain NSChain LibRing FourierGalerkin Enstrophy2D GalerkinForce LerayProj LerayProj2 PlanarCN
  DyadicSmallGlobal PlanarInv CN3DEnergy CN3DGlobal CN3DDissip ReturnCheb

section Ord
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}

theorem shift_dissip (h10 : K.one ≠ K.zero) (l : List I) (δ : I → I → I → R) (ι h ν : R) (k : I → V3 R) (κ w : I → R)
    (a : Nat → I → V3 R) (hw : ∀ r, O.nn (w r)) (hh : O.nn h) (hν : O.nn ν)
    (hκ : ∀ r, K.mul (dot3 K (k r) (k r)) (κ r) = K.one) (h0 : ∀ r, dot3 K (k r) (a 0 r) = K.zero)
    (htri : ∀ p q r, δ p q r = K.zero ∨ (δ p q r = K.one ∧ add3 K (k q) (k r) = neg3 K (k p)))
    (hsym : ∀ p q r, δ p q r = δ p r q) (h2 : ∀ x : R, K.add x x = K.zero → x = K.zero)
    (st : ∀ t r, StepV K h ν (w r) (a (t + 1) r) (a t r)
      (proj K (κ r) (k r) (Nl K l δ ι k (sv3 K (a t) (a (t + 1))) (sv3 K (a t) (a (t + 1))) r))) (A m : Nat) :
    Le K O.toCone (K.mul (K.mul h ν) (sumN K (fun i => D K l w (a (A + i)) (a (A + i + 1))) m)) (E K l (a 0)) :=
  le_trans' K O.toCone _ _ _
    (dissip_le K O h10 l δ ι h ν k κ w (fun t => a (A + t)) hw hh hν hκ
      (div_all3 K O h10 l δ ι h ν k κ w a hw hh hν hκ h0 st A) htri hsym h2 (fun t => st (A + t)) m)
    (cn3d_global K O h10 l δ ι h ν k κ w a hw hh hν hκ h0 htri hsym h2 st A)

/-- **Return of small midpoint enstrophy** in every window of length m, once hνλm > E(a_0). -/
theorem cn3d_return (h10 : K.one ≠ K.zero) (l : List I) (δ : I → I → I → R) (ι h ν : R) (k : I → V3 R) (κ w : I → R)
    (a : Nat → I → V3 R) (hw : ∀ r, O.nn (w r)) (hh : O.nn h) (hν : O.nn ν)
    (hκ : ∀ r, K.mul (dot3 K (k r) (k r)) (κ r) = K.one) (h0 : ∀ r, dot3 K (k r) (a 0 r) = K.zero)
    (htri : ∀ p q r, δ p q r = K.zero ∨ (δ p q r = K.one ∧ add3 K (k q) (k r) = neg3 K (k p)))
    (hsym : ∀ p q r, δ p q r = δ p r q) (h2 : ∀ x : R, K.add x x = K.zero → x = K.zero)
    (st : ∀ t r, StepV K h ν (w r) (a (t + 1) r) (a t r)
      (proj K (κ r) (k r) (Nl K l δ ι k (sv3 K (a t) (a (t + 1))) (sv3 K (a t) (a (t + 1))) r)))
    (s : Nat → Bool) (lam : R)
    (hs : ∀ t, s t = true → Le K O.toCone lam (D K l w (a t) (a (t + 1))))
    (hf : ∀ t, s t = false → Le K O.toCone (D K l w (a t) (a (t + 1))) lam)
    (A m : Nat) (hgap : ¬ Le K O.toCone (K.mul (K.mul h ν) (K.mul lam (castN K m))) (E K l (a 0))) :
    ∃ i, i < m ∧ Le K O.toCone (D K l w (a (A + i)) (a (A + i + 1))) lam :=
  ret_small K O s h ν lam (E K l (a 0)) (fun t => D K l w (a t) (a (t + 1))) A m hh hν
    (fun _ => lnn K O.toCone _ (fun r => O.nn_mul _ _ (hw r) (d3nn K O.toCone _)) l) hs hf
    (shift_dissip K O h10 l δ ι h ν k κ w a hw hh hν hκ h0 htri hsym h2 st A m) hgap

end Ord
end CN3DReturn

#print axioms CN3DReturn.shift_dissip
#print axioms CN3DReturn.cn3d_return
