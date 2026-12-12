/-
  ns/RiemannGalerkin.lean — T37 cycle 1912 (goal G860e, piece b5b; G764b): the Riemann sums of the integrated
  Galerkin equation converge with an explicit level-to-level residual. For a step-halving family a_j (level j has step
  s_j, s_{j+1} + s_{j+1} = s_j, n_{j+1} = 2n_j, n_j·s_{j+1} = T'), each level a Galerkin implicit-viscosity scheme on l,
  with
    the step-size bound  Qe(a_j(k), a_{j+1}(2k)) ≤ X·hʲ          (StepUniformS),
    the H² ball          Z(a_j(m)) ≤ Za, A(a_j(m)) ≤ Ab, Σ_r|N_r(a_j(m))|² ≤ BN,
    step sizes           s_{j+1}² ≤ S₀·hʲ,   weights 1 ≤ w_r, w_q ≤ W on l,
  the sums S_j = Σ_{k<n_j} s_j·(N_r(a_j(k)).x − c·a_j(k+1)_r.x) are Cauchy (2h = 1, Archimedean field):
    riemann_galerkin   RiemannLevel.riemann_level with qa, qf (LevelQ), sa (StepLevel), sf (LevelS).
  With RealIntegral (lim a(T) − lim a(0) ≈ lim S_j for c = νw_r) the limit coefficients satisfy the integrated Galerkin
  equation, the Riemann residual between levels being O(2^{−j/2}) explicitly.
  Lean 4 core plus ns/LevelS.
-/
import ns.LevelS

namespace RiemannGalerkin
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstGalerkin ForceTwoScale ForceBilin EnstDiff LatticeSum ForceDiff
  RealCoef DyadicCoef StepCauchy QeComp ForceLipZ EnstStep LibCS LibCauchy RealBridge RealArch EnstGronwall RiemannLevel

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
theorem riemann_galerkin (arch : ∀ x, ∃ n, Le K O.toCone x (castN K n))
    (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (Rc t0 : Nat) (hRM : Rc ≤ M)
    (ι ν iν W Za Ab BN X S0 h T' c Lc : R) (hν : O.nn ν) (hi : O.nn iν) (hνi : K.mul ν iν = K.one) (hWn : O.nn W)
    (hX : O.nn X) (hS0 : O.nn S0) (hBN : O.nn BN) (hAb : O.nn Ab) (hLc : O.nn Lc) (hh : O.nn h)
    (hh2 : K.mul h (tw K) = K.one)
    (hW : ∀ q, q ∈ l → Le K O.toCone (wt K kz q) W)
    (hL : Lc = K.add (K.add
          (K.mul (K.add K.one K.one) (K.mul (K.add K.one K.one) (K.mul (K.mul ι ι)
            (K.mul (K.add (K.mul (castN K (cube Rc)) K.one) (K.mul (castN K 135) (iv K inv (Rc + 1)))) Za))))
          (K.mul (K.add K.one K.one) (K.mul (K.add K.one K.one) (K.mul (K.mul ι ι) (K.mul W
            (K.mul (K.add (K.mul (castN K (cube Rc)) (K.mul (inv (castN K (t0 + 1))) (inv (castN K (t0 + 1)))))
                (K.mul (castN K 135) (iv K inv (Rc + 1)))) Za))))))
          (K.mul (K.add K.one K.one) (K.mul (K.mul ι ι) (K.mul Ab (castN K 135)))))
    (a : Nat → Nat → I → V3 R) (s : Nat → R) (n : Nat → Nat) (hsn : ∀ j, O.nn (s j))
    (hstep : ∀ j m r, Step K (s j) ν (wt K kz r) (a j (m + 1) r) (a j m r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a j m) (a j m) r))
    (hn2 : ∀ j, n (j + 1) = 2 * n j) (hs2 : ∀ j, K.add (s (j + 2)) (s (j + 2)) = s (j + 1))
    (hnT : ∀ j, K.mul (castN K (n j)) (s (j + 1)) = T')
    (hss : ∀ j, Le K O.toCone (K.mul (s (j + 1)) (s (j + 1))) (K.mul S0 (pwr K h j)))
    (hQ : ∀ j k, Le K O.toCone (Qe K ν (s (j + 1)) l kz (a j k) (a (j + 1) (2 * k))) (K.mul X (pwr K h j)))
    (hZ : ∀ j m, Le K O.toCone (lsum K (fun q => K.mul (wt K kz q) (dot3 K (a j m q) (a j m q))) l) Za)
    (hA : ∀ j m, Le K O.toCone (lsum K (fun q => K.mul (K.mul (wt K kz q) (wt K kz q)) (dot3 K (a j m q) (a j m q))) l) Ab)
    (hN : ∀ j m, Le K O.toCone (lsum K (fun r => dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a j m) (a j m) r)
      (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a j m) (a j m) r)) l) BN)
    (r : I) (hr : r ∈ l) (hw1 : Le K O.toCone K.one (wt K kz r)) :
    Cauchy K (posO K O) (fun j => sumN K (fun k => K.mul (K.add (s (j + 1)) (s (j + 1)))
      (sub K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a j k) (a j k) r).x (K.mul c (a j (k + 1) r).x))) (n j)) := by
  have two : O.nn (K.add K.one K.one) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  have hx : ∀ u v : V3 R, (sub3 K u v).x = sub K u.x v.x := fun _ _ => rfl
  have hZa : O.nn Za := ForceLipZ.nn_of_le K O _ _ (lsum_nn K O.toCone _ (fun _ => O.nn_mul _ _ (dot3_nn K O.toCone _) (dot3_nn K O.toCone _)) l) (hZ 0 0)
  -- component bounds: (N_r.x)² ≤ BN, (a_r.x)² ≤ Za
  have nB : ∀ j m, Le K O.toCone (K.mul (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a j m) (a j m) r).x
      (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a j m) (a j m) r).x) BN := fun j m =>
    le_trans' K O.toCone _ _ _ (comp_x K O _) (le_trans' K O.toCone _ _ _
      (term_le K O (fun r => dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a j m) (a j m) r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a j m) (a j m) r)) (fun _ => dot3_nn K O.toCone _) l r hr) (hN j m))
  have aB : ∀ j m, Le K O.toCone (K.mul (a j m r).x (a j m r).x) Za := fun j m =>
    le_trans' K O.toCone _ _ _ (comp_x K O _) (le_trans' K O.toCone _ _ _ (le_mu K O _ _ hw1 (dot3_nn K O.toCone _))
      (le_trans' K O.toCone _ _ _ (term_le K O (fun q => K.mul (wt K kz q) (dot3 K (a j m q) (a j m q)))
        (fun _ => O.nn_mul _ _ (dot3_nn K O.toCone _) (dot3_nn K O.toCone _)) l r hr) (hZ j m)))
  refine riemann_level K O inv mul_inv arch
    (fun j k => (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a j k) (a j k) r).x) (fun j k => (a j k r).x) c
    (K.mul iν X) (K.mul Lc (K.mul iν X))
    (K.mul S0 (K.add (K.mul (K.add K.one K.one) BN) (K.mul (K.add K.one K.one) (K.mul (K.mul (K.mul ν ν) (K.mul W W)) Za))))
    (K.mul Lc (K.mul W (K.mul S0 (K.add (K.mul (K.add K.one K.one) BN) (K.mul (K.add K.one K.one) (K.mul (K.mul ν ν) Ab))))))
    h T' n (fun j => s (j + 1)) (O.nn_mul _ _ hi hX) (O.nn_mul _ _ hLc (O.nn_mul _ _ hi hX))
    (O.nn_mul _ _ hS0 (O.nn_add _ _ (O.nn_mul _ _ two hBN) (O.nn_mul _ _ two (O.nn_mul _ _ (O.nn_mul _ _ (O.nn_sq ν) (O.nn_mul _ _ hWn hWn)) hZa))))
    (O.nn_mul _ _ hLc (O.nn_mul _ _ hWn (O.nn_mul _ _ hS0 (O.nn_add _ _ (O.nn_mul _ _ two hBN) (O.nn_mul _ _ two (O.nn_mul _ _ (O.nn_sq ν) hAb))))))
    hh hh2 (fun j => hsn (j + 1)) hnT hn2 hs2 ?_ ?_ ?_ ?_
  · intro j k
    exact LevelQ.qa_comp K O ν (s (j + 1)) iν X (pwr K h j) hν (hsn (j + 1)) hi hνi l kz (a j k) (a (j + 1) (2 * k)) r hr hw1
      (fun v => v.x) (comp_x K O) hx (hQ j k)
  · intro j k
    exact LevelQ.qf_comp K O inv mul_inv h10 l kz hd h1 M hM Rc t0 hRM ι W Za Ab ν (s (j + 1)) iν X (pwr K h j) Lc hW
      (a j k) (a (j + 1) (2 * k)) (hsn (j + 1)) hi hνi hLc (hZ (j + 1) (2 * k)) (hA j k) hL (hQ j k) r hr
      (fun v => v.x) (comp_x K O) hx
  · intro j m
    exact StepLevel.sa_bound K O (s (j + 1)) ν (wt K kz r) _ _ _ BN Za W S0 (pwr K h j) (hstep (j + 1) m r).1
      (hsn (j + 1)) hν (dot3_nn K O.toCone _) hBN hZa (hW r hr) (nB (j + 1) m) (aB (j + 1) m) (hss j)
  · intro j m
    exact LevelS.sf_comp K O inv mul_inv h10 l kz hd h1 M hM Rc t0 hRM ι W Za Ab ν (s (j + 1)) S0 (pwr K h j) BN Ab Lc
      hW hWn hLc (hsn (j + 1)) hν (a (j + 1) (m + 1)) (a (j + 1) m) (hstep (j + 1) m) (hZ (j + 1) (m + 1)) (hA (j + 1) m) hL
      (hN (j + 1) m) (hA (j + 1) m) (hss j) r hr (fun v => v.x) (comp_x K O) hx

end Gen
end RiemannGalerkin

#print axioms RiemannGalerkin.riemann_galerkin
