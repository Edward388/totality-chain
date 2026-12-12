/-
  ns/LevelS.lean — T37 cycle 1910 (goal G860e, piece b5a): the force moves by O(step) over one fine step, giving the
  bound sf of RiemannLevel. For a Galerkin step b(m) → b(m+1) of size s with s² ≤ S₀·p, Σ_r|N_r(b(m))|² ≤ BN,
  Σ_r w_r²|b_r(m)|² ≤ BA, weights ≤ W on l:
    z_le_w    Z(d) ≤ W·Σ_r |d_r|²
    sf_comp   (f(N_r(b(m+1))) − f(N_r(b(m))))² ≤ (L·(W·(S₀·(2BN + 2ν²BA))))·p
  (ForceLipZ.force_lip along the step, TimeLip.time_lip for Σ|b(m+1) − b(m)|²).
  Lean 4 core plus ns/LevelQ, ns/TimeLip, ns/StepLevel.
-/
import ns.LevelQ
import ns.TimeLip
import ns.StepLevel

namespace LevelS
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstGalerkin ForceTwoScale ForceBilin EnstDiff LatticeSum ForceDiff
  RealCoef DyadicCoef StepCauchy QeComp ForceLipZ EnstStep

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}

theorem z_le_w (kz : I → Mode) (l : List I) (W : R) (hW : ∀ q, q ∈ l → Le K O.toCone (wt K kz q) W) (d : I → V3 R) :
    Le K O.toCone (lsum K (fun q => K.mul (wt K kz q) (dot3 K (d q) (d q))) l) (K.mul W (lsum K (fun q => dot3 K (d q) (d q)) l)) := by
  rw [← lsum_mul_left K W]
  exact lsum_le_mem K O _ _ l (fun q hq => le_mul_right' K O.toCone (hW q hq) (dot3_nn K O.toCone (d q)))

variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
theorem sf_comp (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (Rc t0 : Nat) (hRM : Rc ≤ M)
    (ι W Za Ab ν s S0 p BN BA Lc : R) (hW : ∀ q, q ∈ l → Le K O.toCone (wt K kz q) W) (hWn : O.nn W) (hLc : O.nn Lc)
    (hs0 : O.nn s) (hν : O.nn ν) (b' b : I → V3 R)
    (hstep : ∀ r, Step K s ν (wt K kz r) (b' r) (b r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) b b r))
    (hZb : Le K O.toCone (lsum K (fun q => K.mul (wt K kz q) (dot3 K (b' q) (b' q))) l) Za)
    (hAa : Le K O.toCone (lsum K (fun q => K.mul (K.mul (wt K kz q) (wt K kz q)) (dot3 K (b q) (b q))) l) Ab)
    (hL : Lc = K.add (K.add
          (K.mul (K.add K.one K.one) (K.mul (K.add K.one K.one) (K.mul (K.mul ι ι)
            (K.mul (K.add (K.mul (castN K (cube Rc)) K.one) (K.mul (castN K 135) (iv K inv (Rc + 1)))) Za))))
          (K.mul (K.add K.one K.one) (K.mul (K.add K.one K.one) (K.mul (K.mul ι ι) (K.mul W
            (K.mul (K.add (K.mul (castN K (cube Rc)) (K.mul (inv (castN K (t0 + 1))) (inv (castN K (t0 + 1)))))
                (K.mul (castN K 135) (iv K inv (Rc + 1)))) Za))))))
          (K.mul (K.add K.one K.one) (K.mul (K.mul ι ι) (K.mul Ab (castN K 135)))))
    (hBN : Le K O.toCone (lsum K (fun r => dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) b b r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) b b r)) l) BN)
    (hBA : Le K O.toCone (lsum K (fun r => K.mul (K.mul (wt K kz r) (wt K kz r)) (dot3 K (b r) (b r))) l) BA)
    (hss : Le K O.toCone (K.mul s s) (K.mul S0 p)) (r : I) (hr : r ∈ l)
    (f : V3 R → R) (hfc : ∀ w, Le K O.toCone (K.mul (f w) (f w)) (dot3 K w w))
    (hf : ∀ u v, f (sub3 K u v) = sub K (f u) (f v)) :
    Le K O.toCone
      (K.mul (sub K (f (Nl K l (TriadSparse.delta K kz) ι (kv K kz) b' b' r)) (f (Nl K l (TriadSparse.delta K kz) ι (kv K kz) b b r)))
        (sub K (f (Nl K l (TriadSparse.delta K kz) ι (kv K kz) b' b' r)) (f (Nl K l (TriadSparse.delta K kz) ι (kv K kz) b b r))))
      (K.mul (K.mul Lc (K.mul W (K.mul S0 (K.add (K.mul (K.add K.one K.one) BN) (K.mul (K.add K.one K.one) (K.mul (K.mul ν ν) BA)))))) p) := by
  have two : O.nn (K.add K.one K.one) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  have fl := force_lip K O inv mul_inv h10 l kz hd h1 M hM Rc t0 hRM ι W Za Ab hW b' b hZb hAa
  rw [← hL] at fl
  have tl := term_le K O (fun r => dot3 K (sub3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) b' b' r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) b b r))
      (sub3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) b' b' r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) b b r)))
    (fun r => dot3_nn K O.toCone _) l r hr
  have cf := hfc (sub3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) b' b' r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) b b r))
  rw [hf] at cf
  have zw := z_le_w K O kz l W hW (dF K b' b)
  have tlip := TimeLip.time_lip K O.toCone l s ν hs0 hν (wt K kz) (fun r => dot3_nn K O.toCone _) b' b
    (fun r => Nl K l (TriadSparse.delta K kz) ι (kv K kz) b b r) hstep
  have hBNn : O.nn BN := ForceLipZ.nn_of_le K O _ _ (lsum_nn K O.toCone _ (fun _ => dot3_nn K O.toCone _) l) hBN
  have hBAn : O.nn BA := ForceLipZ.nn_of_le K O _ _ (lsum_nn K O.toCone _ (fun _ => O.nn_mul _ _ (O.nn_sq _) (dot3_nn K O.toCone _)) l) hBA
  -- Σ|b' − b|² ≤ 2s²·BN + 2s²ν²·BA ≤ S₀p·(2BN + 2ν²BA)
  have t2 : Le K O.toCone (K.add (K.mul (K.mul (K.add K.one K.one) (K.mul s s)) (lsum K (fun r => dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) b b r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) b b r)) l))
        (K.mul (K.mul (K.add K.one K.one) (K.mul (K.mul s s) (K.mul ν ν))) (lsum K (fun r => K.mul (K.mul (wt K kz r) (wt K kz r)) (dot3 K (b r) (b r))) l)))
      (K.mul (K.mul S0 p) (K.add (K.mul (K.add K.one K.one) BN) (K.mul (K.add K.one K.one) (K.mul (K.mul ν ν) BA)))) := by
    have u1 := StepLevel.mul_le2 K O (K.mul s s) (K.mul S0 p) _ BN (O.nn_sq s) hBNn hss hBN
    have u2 := StepLevel.mul_le2 K O (K.mul s s) (K.mul S0 p) _ (K.mul (K.mul ν ν) BA) (O.nn_sq s) (O.nn_mul _ _ (O.nn_sq ν) hBAn) hss
      (le_mul_nn K O.toCone (K.mul ν ν) _ _ (O.nn_sq ν) hBA)
    refine le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩ (le_trans' K O.toCone _ _ _
      (le_add' K O.toCone _ _ _ _ (le_mul_nn K O.toCone _ _ _ two u1) (le_mul_nn K O.toCone _ _ _ two u2)) ⟨K.zero, O.nn_zero, ?_⟩)
    · lib_ring
    · lib_ring
  have dsum : Le K O.toCone (lsum K (fun q => dot3 K (dF K b' b q) (dF K b' b q)) l)
      (K.mul (K.mul S0 p) (K.add (K.mul (K.add K.one K.one) BN) (K.mul (K.add K.one K.one) (K.mul (K.mul ν ν) BA)))) :=
    le_trans' K O.toCone _ _ _ tlip t2
  refine le_trans' K O.toCone _ _ _ cf (le_trans' K O.toCone _ _ _ tl (le_trans' K O.toCone _ _ _ fl
    (le_trans' K O.toCone _ _ _ (le_mul_nn K O.toCone Lc _ _ hLc (le_trans' K O.toCone _ _ _ zw (le_mul_nn K O.toCone W _ _ hWn dsum)))
      ⟨K.zero, O.nn_zero, by lib_ring⟩)))

end Gen
end LevelS

#print axioms LevelS.z_le_w
#print axioms LevelS.sf_comp
