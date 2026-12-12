/-
  ns/LevelQ.lean — T37 cycle 1908 (goal G860e, piece b4b): the equal-time per-level bounds qa, qf of RiemannLevel from
  the step-size distance. If Qe(a, b) ≤ X·p (a, b the level-j and level-(j+1) states at the same time; StepUniformS),
  ν·iν = 1, and r ∈ l with |k_r|² ≥ 1:
    qa_comp   (f(b_r) − f(a_r))² ≤ (iν·X)·p                          (any component selector f)
    z_le_qe   ν·Z(u − v) ≤ Qe(u, v)
    qf_comp   (f(N_r(b,b)) − f(N_r(a,a)))² ≤ (L·(iν·X))·p           (ForceLipZ with Z(b) ≤ Za, A(a) ≤ Ab)
  Lean 4 core plus ns/ForceLipZ, ns/RHUniform.
-/
import ns.ForceLipZ
import ns.RHUniform

namespace LevelQ
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstGalerkin ForceTwoScale ForceBilin EnstDiff LatticeSum ForceDiff
  RealCoef DyadicCoef StepCauchy QeComp ForceLipZ

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}

theorem qa_comp (ν k iν X p : R) (hν : O.nn ν) (hk : O.nn k) (hi : O.nn iν) (hνi : K.mul ν iν = K.one)
    (l : List I) (kz : I → Mode) (a b : I → V3 R) (r : I) (hr : r ∈ l) (hw : Le K O.toCone K.one (wt K kz r))
    (f : V3 R → R) (hfc : ∀ w, Le K O.toCone (K.mul (f w) (f w)) (dot3 K w w))
    (hf : ∀ u v, f (sub3 K u v) = sub K (f u) (f v))
    (hQ : Le K O.toCone (Qe K ν k l kz a b) (K.mul X p)) :
    Le K O.toCone (K.mul (sub K (f (b r)) (f (a r))) (sub K (f (b r)) (f (a r)))) (K.mul (K.mul iν X) p) := by
  have c := qe_comp K O ν k hν hk l kz b a r hr hw f hfc
  rw [RHUniform.qe_symm K ν k l kz b a] at c
  have d := div_nu K O ν iν _ _ hi hνi (le_trans' K O.toCone _ _ _ c hQ)
  rw [show f (dF K b a r) = sub K (f (b r)) (f (a r)) from hf _ _] at d
  exact le_trans' K O.toCone _ _ _ d ⟨K.zero, O.nn_zero, by lib_ring⟩

theorem z_le_qe (ν k : R) (hk : O.nn k) (l : List I) (kz : I → Mode) (u v : I → V3 R) :
    Le K O.toCone (K.mul ν (lsum K (fun p => K.mul (wt K kz p) (dot3 K (dF K u v p) (dF K u v p))) l)) (Qe K ν k l kz u v) :=
  ⟨_, O.nn_mul _ _ (O.nn_mul _ _ hk (O.nn_sq ν))
    (lsum_nn K O.toCone _ (fun _ => O.nn_mul _ _ (O.nn_sq _) (dot3_nn K O.toCone _)) l), rfl⟩

variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
theorem qf_comp (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (Rc t0 : Nat) (hRM : Rc ≤ M)
    (ι W Za Ab ν k iν X p Lc : R) (hW : ∀ q, q ∈ l → Le K O.toCone (wt K kz q) W) (a b : I → V3 R)
    (hk : O.nn k) (hi : O.nn iν) (hνi : K.mul ν iν = K.one) (hLc : O.nn Lc)
    (hZb : Le K O.toCone (lsum K (fun q => K.mul (wt K kz q) (dot3 K (b q) (b q))) l) Za)
    (hAa : Le K O.toCone (lsum K (fun q => K.mul (K.mul (wt K kz q) (wt K kz q)) (dot3 K (a q) (a q))) l) Ab)
    (hL : Lc = K.add (K.add
          (K.mul (K.add K.one K.one) (K.mul (K.add K.one K.one) (K.mul (K.mul ι ι)
            (K.mul (K.add (K.mul (castN K (cube Rc)) K.one) (K.mul (castN K 135) (iv K inv (Rc + 1)))) Za))))
          (K.mul (K.add K.one K.one) (K.mul (K.add K.one K.one) (K.mul (K.mul ι ι) (K.mul W
            (K.mul (K.add (K.mul (castN K (cube Rc)) (K.mul (inv (castN K (t0 + 1))) (inv (castN K (t0 + 1)))))
                (K.mul (castN K 135) (iv K inv (Rc + 1)))) Za))))))
          (K.mul (K.add K.one K.one) (K.mul (K.mul ι ι) (K.mul Ab (castN K 135)))))
    (hQ : Le K O.toCone (Qe K ν k l kz a b) (K.mul X p)) (r : I) (hr : r ∈ l)
    (f : V3 R → R) (hfc : ∀ w, Le K O.toCone (K.mul (f w) (f w)) (dot3 K w w))
    (hf : ∀ u v, f (sub3 K u v) = sub K (f u) (f v)) :
    Le K O.toCone
      (K.mul (sub K (f (Nl K l (TriadSparse.delta K kz) ι (kv K kz) b b r)) (f (Nl K l (TriadSparse.delta K kz) ι (kv K kz) a a r)))
        (sub K (f (Nl K l (TriadSparse.delta K kz) ι (kv K kz) b b r)) (f (Nl K l (TriadSparse.delta K kz) ι (kv K kz) a a r))))
      (K.mul (K.mul Lc (K.mul iν X)) p) := by
  have fl := force_lip K O inv mul_inv h10 l kz hd h1 M hM Rc t0 hRM ι W Za Ab hW b a hZb hAa
  rw [← hL] at fl
  have tl := term_le K O (fun r => dot3 K (sub3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) b b r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) a a r))
      (sub3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) b b r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) a a r)))
    (fun r => dot3_nn K O.toCone _) l r hr
  have cf := hfc (sub3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) b b r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) a a r))
  rw [hf] at cf
  have zq := z_le_qe K O ν k hk l kz b a
  rw [RHUniform.qe_symm K ν k l kz b a] at zq
  have zd := div_nu K O ν iν _ _ hi hνi (le_trans' K O.toCone _ _ _ zq hQ)
  refine le_trans' K O.toCone _ _ _ cf (le_trans' K O.toCone _ _ _ tl (le_trans' K O.toCone _ _ _ fl
    (le_trans' K O.toCone _ _ _ (le_mul_nn K O.toCone Lc _ _ hLc zd) ⟨K.zero, O.nn_zero, by lib_ring⟩)))

end Gen
end LevelQ

#print axioms LevelQ.qa_comp
#print axioms LevelQ.z_le_qe
#print axioms LevelQ.qf_comp
