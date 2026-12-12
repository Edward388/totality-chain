/-
  ns/ForceDiffW.lean — T37 cycle 1107 (goal G717, piece b7): the H¹-weighted force difference, uniform in the
  truncation, over an ordered field. With d = a − b and N(a,a) − N(b,b) = N(d,a) + N(b,d) (ForceDiff.diff_eq):
    force_diffW   Σ_r w_r|N_r(a,a) − N_r(b,b)|²
                    ≤ 2·ι²B(d)(2S₁Z(a) + 2S₀A(a)) + 2·ι²B(b)(2S₁Z(d) + 2S₀A(d))
  (ForceH2Bi twice; B = Σw³|·|², Z = Σw|·|², A = Σw²|·|², S₁ ≤ 3·135, S₀ ≤ 135 by EnstH2). In the step-size defect
  d = b₁ − a₀ is O(k) in H³ (TimeLipW with V = w³, ForceH4, EnstH4).

  Lean 4 core plus ns/ForceH2Bi, ns/ForceDiff, ns/ForceTwoScale (sq2).
-/
import ns.ForceH2Bi
import ns.ForceDiff

namespace ForceDiffW
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstGalerkin ForceTwoScale ForceSobW CastZAdd WeightH2 LatticeSum
  LatticeBound ForceH2 ForceH2Bi ForceDiff EnstDiff

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

def Bw (kz : I → Mode) (l : List I) (u : I → V3 R) : R :=
  lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (wt K kz p)) (dot3 K (u p) (u p))) l
def Zw (kz : I → Mode) (l : List I) (u : I → V3 R) : R := lsum K (fun q => K.mul (wt K kz q) (dot3 K (u q) (u q))) l
def Aw (kz : I → Mode) (l : List I) (u : I → V3 R) : R :=
  lsum K (fun q => K.mul (K.mul (wt K kz q) (wt K kz q)) (dot3 K (u q) (u q))) l
def S1w (kz : I → Mode) (l : List I) : R :=
  lsum K (fun p => K.mul (K.mul (cube3 K (ivn K inv kz p)) (cube3 K (ivn K inv kz p))) (wt K kz p)) l
def S0w (kz : I → Mode) (l : List I) : R := lsum K (fun p => K.mul (cube3 K (ivn K inv kz p)) (cube3 K (ivn K inv kz p))) l

include mul_inv h10 in
theorem force_diffW (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (ι : R) (a b : I → V3 R) :
    Le K O.toCone
      (lsum K (fun r => K.mul (wt K kz r) (dot3 K (sub3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) a a r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) b b r))
        (sub3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) a a r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) b b r)))) l)
      (K.add
        (K.mul (K.add K.one K.one) (K.mul (K.mul ι ι) (K.mul (Bw K kz l (dF K a b))
          (K.add (K.mul (K.add K.one K.one) (K.mul (S1w K inv kz l) (Zw K kz l a)))
            (K.mul (K.add K.one K.one) (K.mul (S0w K inv kz l) (Aw K kz l a)))))))
        (K.mul (K.add K.one K.one) (K.mul (K.mul ι ι) (K.mul (Bw K kz l b)
          (K.add (K.mul (K.add K.one K.one) (K.mul (S1w K inv kz l) (Zw K kz l (dF K a b))))
            (K.mul (K.add K.one K.one) (K.mul (S0w K inv kz l) (Aw K kz l (dF K a b))))))))) := by
  rw [lsum_ext K _ _ (fun r => by rw [diff_eq K l _ ι _ a b r]) l]
  have two : O.nn (K.add K.one K.one) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  have s1 := lsum_le K O.toCone _ _ (fun r => le_mul_nn K O.toCone (wt K kz r) _ _ (dot3_nn K O.toCone _) (sq2 K O
    (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (dF K a b) a r)
    (Nl K l (TriadSparse.delta K kz) ι (kv K kz) b (dF K a b) r))) l
  have e : lsum K (fun r => K.mul (wt K kz r) (K.add (K.mul (K.add K.one K.one)
        (dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (dF K a b) a r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (dF K a b) a r)))
      (K.mul (K.add K.one K.one) (dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) b (dF K a b) r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) b (dF K a b) r))))) l
      = K.add (K.mul (K.add K.one K.one) (lsum K (fun r => K.mul (wt K kz r)
          (dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (dF K a b) a r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (dF K a b) a r))) l))
        (K.mul (K.add K.one K.one) (lsum K (fun r => K.mul (wt K kz r)
          (dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) b (dF K a b) r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) b (dF K a b) r))) l)) := by
    rw [← lsum_mul_left, ← lsum_mul_left, ← lsum_add]
    exact lsum_ext K _ _ (fun r => by lib_ring) l
  rw [e] at s1
  refine le_trans' K O.toCone _ _ _ s1 (le_add' K O.toCone _ _ _ _ ?_ ?_)
  · exact le_mul_nn K O.toCone _ _ _ two (force_h2_bi K O inv mul_inv h10 l kz hd h1 ι (dF K a b) a)
  · exact le_mul_nn K O.toCone _ _ _ two (force_h2_bi K O inv mul_inv h10 l kz hd h1 ι b (dF K a b))

end Gen

end ForceDiffW

#print axioms ForceDiffW.force_diffW
