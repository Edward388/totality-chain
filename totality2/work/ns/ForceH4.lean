/-
  ns/ForceH4.lean — T37 cycle 1103 (goal G717, piece b5): the H⁴-level bilinear Galerkin force bound, uniform in the
  truncation, over an ordered field. For integer modes (nonzero, distinct on l), w_r = |k_r|², W = w³:
    tri6        |k_r|⁶ ≤ 32(|k_p|⁶ + |k_q|⁶) for integer triads   ((a+b)³ ≤ 4(a³ + b³) for a, b ≥ 0)
    force_h4    Σ_r w_r³|N_r(u,v)|² ≤ ι²·B₅(u)·(32·(S₁·Z(v) + S₀·Σ w⁴|v|²)),   B₅(u) = Σ w⁵|u|²,
  with S₁ = Σ_p |k_p|_∞^{−10}w_p³ and S₀ = Σ_p |k_p|_∞^{−10}.
  ForceSobW.total_sobWc with W = |k|⁶, c = 32, μ = |k|_∞⁵.

  Lean 4 core plus ns/ForceH3, ns/Tri4, ns/ForceSobW (total_sobWc).
-/
import ns.ForceH3

namespace ForceH4
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstGalerkin ForceTwoScale ForceSobW CastZAdd WeightH2 LatticeSum
  LatticeBound ForceH2 Tri4 LatticeStep ForceH3

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

def k32 : R := K.mul (k8 K) (K.add (K.add K.one K.one) (K.add K.one K.one))
def cb (y : R) : R := K.mul (K.mul y y) y
def q5 (x : R) : R := K.mul (p4 K x) x
def w3 (kz : I → Mode) (r : I) : R := K.mul (K.mul (wt K kz r) (wt K kz r)) (wt K kz r)

theorem nn32 : O.nn (k32 K) := by
  have two : O.nn (K.add K.one K.one) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  exact O.nn_mul _ _ (O.nn_add _ _ (O.nn_add _ _ two two) (O.nn_add _ _ two two)) (O.nn_add _ _ two two)

theorem tri6 (kp kq kr : Mode) (h : TriadSparse.tadd (TriadSparse.tadd kp kq) kr = TriadSparse.zero3) :
    Le K O.toCone (cb K (dot3 K (kvec K kr) (kvec K kr)))
      (K.mul (k32 K) (K.add (cb K (dot3 K (kvec K kp) (kvec K kp))) (cb K (dot3 K (kvec K kq) (kvec K kq))))) := by
  have t := tri_sq K O.toCone kp kq kr h
  have na : O.nn (dot3 K (kvec K kp) (kvec K kp)) := ForceBound.dot3_nn K O.toCone _
  have nb : O.nn (dot3 K (kvec K kq) (kvec K kq)) := ForceBound.dot3_nn K O.toCone _
  have nr : O.nn (dot3 K (kvec K kr) (kvec K kr)) := ForceBound.dot3_nn K O.toCone _
  generalize dot3 K (kvec K kp) (kvec K kp) = a at t na ⊢
  generalize dot3 K (kvec K kq) (kvec K kq) = b at t nb ⊢
  generalize dot3 K (kvec K kr) (kvec K kr) = c at t nr ⊢
  have hs : O.nn (K.add (K.add a a) (K.add b b)) := O.nn_add _ _ (O.nn_add _ _ na na) (O.nn_add _ _ nb nb)
  have sq := EnstLocal.sq_mono K O _ _ nr hs t
  have c3 := TruncRate.mm K O _ _ _ _ (O.nn_sq c) hs sq t
  have one := RatModel.nn_one' K O.toCone
  refine le_trans' K O.toCone _ _ _ c3 ⟨K.mul (k8 K) (K.mul (K.add (K.add K.one K.one) K.one)
      (K.mul (K.add a b) (K.mul (K.add a (K.neg b)) (K.add a (K.neg b))))),
    O.nn_mul _ _ (by unfold k8; exact O.nn_add _ _ (O.nn_add _ _ (O.nn_add _ _ one one) (O.nn_add _ _ one one)) (O.nn_add _ _ (O.nn_add _ _ one one) (O.nn_add _ _ one one)))
      (O.nn_mul _ _ (O.nn_add _ _ (O.nn_add _ _ one one) one) (O.nn_mul _ _ (O.nn_add _ _ na nb) (O.nn_sq _))), ?_⟩
  unfold k32 cb k8; lib_ring

theorem delta_tri6 (kz : I → Mode) (p q r : I) :
    Le K O.toCone (K.mul (TriadSparse.delta K kz p q r) (w3 K kz r))
      (K.mul (TriadSparse.delta K kz p q r) (K.mul (k32 K) (K.add (w3 K kz p) (w3 K kz q)))) := by
  show Le K O.toCone (K.mul (cond (decide (TriadSparse.tadd (TriadSparse.tadd (kz p) (kz q)) (kz r) = TriadSparse.zero3)) K.one K.zero) _)
    (K.mul (cond (decide (TriadSparse.tadd (TriadSparse.tadd (kz p) (kz q)) (kz r) = TriadSparse.zero3)) K.one K.zero) _)
  cases hd : decide (TriadSparse.tadd (TriadSparse.tadd (kz p) (kz q)) (kz r) = TriadSparse.zero3) with
  | false => exact ⟨K.zero, O.nn_zero, by show K.add (K.mul K.zero _) K.zero = K.mul K.zero _; lib_ring⟩
  | true => exact le_mul_nn K O.toCone K.one _ _ (RatModel.nn_one' K O.toCone) (tri6 K O (kz p) (kz q) (kz r) (of_decide_eq_true hd))

include O mul_inv h10 in
theorem munu5 (kz : I → Mode) (h1 : ∀ p, 1 ≤ nrm (kz p)) (p : I) :
    K.mul (q5 K (nn K kz p)) (q5 K (ivn K inv kz p)) = K.one := by
  have e := nn_ivn K O inv mul_inv h10 kz h1 p
  unfold q5 p4
  calc _ = K.mul (K.mul (K.mul (K.mul (nn K kz p) (ivn K inv kz p)) (K.mul (nn K kz p) (ivn K inv kz p)))
        (K.mul (K.mul (nn K kz p) (ivn K inv kz p)) (K.mul (nn K kz p) (ivn K inv kz p)))) (K.mul (nn K kz p) (ivn K inv kz p)) := by lib_ring
    _ = K.one := by rw [e]; lib_ring

/-- n¹⁰ ≤ w⁵ -/
theorem mu10_le (kz : I → Mode) (p : I) :
    Le K O.toCone (K.mul (q5 K (nn K kz p)) (q5 K (nn K kz p)))
      (K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (K.mul (wt K kz p) (wt K kz p))) (wt K kz p)) := by
  have h := nrm_le_dot K O.toCone (kz p)
  have hn : O.nn (K.mul (nn K kz p) (nn K kz p)) := O.nn_sq _
  have hw : O.nn (wt K kz p) := dot3_nn K O.toCone _
  have s2 := EnstLocal.sq_mono K O _ _ hn hw h
  have s4 := EnstLocal.sq_mono K O _ _ (O.nn_sq _) (O.nn_sq _) s2
  have s5 := TruncRate.mm K O _ _ _ _ (O.nn_mul _ _ (O.nn_sq _) (O.nn_sq _)) hw s4 h
  have e : K.mul (q5 K (nn K kz p)) (q5 K (nn K kz p))
      = K.mul (K.mul (K.mul (K.mul (nn K kz p) (nn K kz p)) (K.mul (nn K kz p) (nn K kz p)))
          (K.mul (K.mul (nn K kz p) (nn K kz p)) (K.mul (nn K kz p) (nn K kz p)))) (K.mul (nn K kz p) (nn K kz p)) := by
    unfold q5 p4; lib_ring
  rw [e]; exact s5

include mul_inv h10 in
theorem force_h4 (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (ι : R) (u v : I → V3 R) :
    Le K O.toCone (lsum K (fun r => K.mul (w3 K kz r) (dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) u v r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) u v r))) l)
      (K.mul (K.mul ι ι) (K.mul (lsum K (fun p => K.mul (K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (K.mul (wt K kz p) (wt K kz p))) (wt K kz p)) (dot3 K (u p) (u p))) l)
        (K.mul (k32 K) (K.add
          (K.mul (lsum K (fun p => K.mul (K.mul (q5 K (ivn K inv kz p)) (q5 K (ivn K inv kz p))) (w3 K kz p)) l)
            (lsum K (fun q => K.mul (wt K kz q) (dot3 K (v q) (v q))) l))
          (K.mul (lsum K (fun p => K.mul (q5 K (ivn K inv kz p)) (q5 K (ivn K inv kz p))) l)
            (lsum K (fun q => K.mul (K.mul (w3 K kz q) (wt K kz q)) (dot3 K (v q) (v q))) l)))))) := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have hw3 : ∀ r, O.nn (w3 K kz r) := fun r => O.nn_mul _ _ (O.nn_sq _) (hw r)
  have T := total_sobWc K O.toCone l (TriadSparse.delta K kz) ι (kv K kz) u v
    (fun p => q5 K (nn K kz p)) (fun p => q5 K (ivn K inv kz p)) (w3 K kz) hw3 (k32 K) (nn32 K O)
    (fun p q r => delta_tri6 K O kz p q r) (delta01 K kz) (munu5 K O inv mul_inv h10 kz h1)
    (fun p r => TriadSparse.spA K O.toCone kz l hd p r) (fun p q => TriadSparse.spB K O.toCone kz l hd p q)
  refine le_trans' K O.toCone _ _ _ T ?_
  have hH := lsum_le K O.toCone _ _ (fun p => le_mul_right' K O.toCone (mu10_le K O kz p) (dot3_nn K O.toCone (u p))) l
  have e : lsum K (fun p => lsum K (fun q => K.mul (K.mul (K.mul (q5 K (ivn K inv kz p)) (q5 K (ivn K inv kz p)))
        (K.mul (k32 K) (K.add (w3 K kz p) (w3 K kz q))))
        (K.mul (dot3 K (kv K kz q) (kv K kz q)) (dot3 K (v q) (v q)))) l) l
      = K.mul (k32 K) (K.add
          (K.mul (lsum K (fun p => K.mul (K.mul (q5 K (ivn K inv kz p)) (q5 K (ivn K inv kz p))) (w3 K kz p)) l)
            (lsum K (fun q => K.mul (wt K kz q) (dot3 K (v q) (v q))) l))
          (K.mul (lsum K (fun p => K.mul (q5 K (ivn K inv kz p)) (q5 K (ivn K inv kz p))) l)
            (lsum K (fun q => K.mul (K.mul (w3 K kz q) (wt K kz q)) (dot3 K (v q) (v q))) l))) := by
    have d1 := double_factor K l (k32 K) (fun p => K.mul (K.mul (q5 K (ivn K inv kz p)) (q5 K (ivn K inv kz p))) (w3 K kz p))
      (fun q => K.mul (wt K kz q) (dot3 K (v q) (v q)))
    have d2 := double_factor K l (k32 K) (fun p => K.mul (q5 K (ivn K inv kz p)) (q5 K (ivn K inv kz p)))
      (fun q => K.mul (K.mul (w3 K kz q) (wt K kz q)) (dot3 K (v q) (v q)))
    rw [show K.mul (k32 K) (K.add
          (K.mul (lsum K (fun p => K.mul (K.mul (q5 K (ivn K inv kz p)) (q5 K (ivn K inv kz p))) (w3 K kz p)) l)
            (lsum K (fun q => K.mul (wt K kz q) (dot3 K (v q) (v q))) l))
          (K.mul (lsum K (fun p => K.mul (q5 K (ivn K inv kz p)) (q5 K (ivn K inv kz p))) l)
            (lsum K (fun q => K.mul (K.mul (w3 K kz q) (wt K kz q)) (dot3 K (v q) (v q))) l)))
        = K.add (K.mul (k32 K) (K.mul (lsum K (fun p => K.mul (K.mul (q5 K (ivn K inv kz p)) (q5 K (ivn K inv kz p))) (w3 K kz p)) l)
            (lsum K (fun q => K.mul (wt K kz q) (dot3 K (v q) (v q))) l)))
          (K.mul (k32 K) (K.mul (lsum K (fun p => K.mul (q5 K (ivn K inv kz p)) (q5 K (ivn K inv kz p))) l)
            (lsum K (fun q => K.mul (K.mul (w3 K kz q) (wt K kz q)) (dot3 K (v q) (v q))) l))) by lib_ring,
      ← d1, ← d2, ← lsum_add]
    apply lsum_ext; intro p
    rw [← lsum_add]
    apply lsum_ext; intro q
    show K.mul (K.mul (K.mul (q5 K (ivn K inv kz p)) (q5 K (ivn K inv kz p)))
        (K.mul (k32 K) (K.add (w3 K kz p) (w3 K kz q))))
        (K.mul (wt K kz q) (dot3 K (v q) (v q))) = _
    lib_ring
  rw [e]
  have nS : O.nn (K.mul (k32 K) (K.add
          (K.mul (lsum K (fun p => K.mul (K.mul (q5 K (ivn K inv kz p)) (q5 K (ivn K inv kz p))) (w3 K kz p)) l)
            (lsum K (fun q => K.mul (wt K kz q) (dot3 K (v q) (v q))) l))
          (K.mul (lsum K (fun p => K.mul (q5 K (ivn K inv kz p)) (q5 K (ivn K inv kz p))) l)
            (lsum K (fun q => K.mul (K.mul (w3 K kz q) (wt K kz q)) (dot3 K (v q) (v q))) l)))) :=
    O.nn_mul _ _ (nn32 K O) (O.nn_add _ _
      (O.nn_mul _ _ (lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_sq _) (hw3 p)) l)
        (lsum_nn K O.toCone _ (fun q => O.nn_mul _ _ (hw q) (dot3_nn K O.toCone _)) l))
      (O.nn_mul _ _ (lsum_nn K O.toCone _ (fun p => O.nn_sq _) l)
        (lsum_nn K O.toCone _ (fun q => O.nn_mul _ _ (O.nn_mul _ _ (hw3 q) (hw q)) (dot3_nn K O.toCone _)) l)))
  exact le_mul_nn K O.toCone _ _ _ (O.nn_sq ι) (ForceSob.le_mul_right' K O.toCone hH nS)

end Gen

end ForceH4

#print axioms ForceH4.nn32
#print axioms ForceH4.tri6
#print axioms ForceH4.delta_tri6
#print axioms ForceH4.munu5
#print axioms ForceH4.mu10_le
#print axioms ForceH4.force_h4
