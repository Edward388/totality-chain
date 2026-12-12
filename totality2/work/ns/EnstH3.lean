/-
  ns/EnstH3.lean — T37 cycle 1093 (goal G717 preparation): the small-data global H³ bound for the implicit-viscosity
  Galerkin scheme, uniform in the truncation, over an ordered field. With B = Σ w³|a|², B₄ = Σ w⁴|a|² (w = |k|²):
    S0h_le / S1h_le   Σ_p |k_p|_∞^{−8} ≤ 135,  Σ_p |k_p|_∞^{−8} w_p² ≤ 9·135
    Z_le_B            Σ w|a|² ≤ Σ w³|a|²   (w ≥ 1 on nonzero integer modes)
    h3_global         c₃ι²(νB_0 + hν²B₄_0) ≤ ν³,  c₃ = 8(9·135 + 135)  ⇒  νB_t + hν²B₄_t ≤ νB_0 + hν²B₄_0 for every t
  (EnstStepV with V = w², ForceH3, then EnstGlobal.q_le with c = c₃ι²).

  Lean 4 core plus ns/ForceH3, ns/EnstH2, ns/EnstStepV, ns/EnstGlobal, ns/LatticeBound.
-/
import ns.ForceH3
import ns.EnstH2

namespace EnstH3
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstGalerkin ForceTwoScale ForceSobW CastZAdd WeightH2 LatticeSum
  LatticeBound LatticeStep ForceH3 Tri4 EnstStep EnstStepV EnstGlobal

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

def k9 : R := K.mul (K.add (K.add K.one K.one) K.one) (K.add (K.add K.one K.one) K.one)

theorem nn9 : O.nn (k9 K) := by
  have three : O.nn (K.add (K.add K.one K.one) K.one) :=
    O.nn_add _ _ (O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)) (RatModel.nn_one' K O.toCone)
  exact O.nn_mul _ _ three three

theorem nn8 : O.nn (k8 K) := by
  have two : O.nn (K.add K.one K.one) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  exact O.nn_add _ _ (O.nn_add _ _ two two) (O.nn_add _ _ two two)

include mul_inv h10 in
theorem pt8_le4 (kz : I → Mode) (h1 : ∀ p, 1 ≤ nrm (kz p)) (p : I) :
    Le K O.toCone (K.mul (p4 K (ivn K inv kz p)) (p4 K (ivn K inv kz p))) (f4 K inv (nrm (kz p))) := by
  have ⟨_, hle⟩ := ivn_le K O inv mul_inv h10 kz h1 p
  have q := TruncRate.mm K O _ _ _ _ (O.nn_sq (ivn K inv kz p)) (RatModel.nn_one' K O.toCone) hle hle
  have m := le_mul_nn K O.toCone (p4 K (ivn K inv kz p)) _ _ (by unfold p4; exact O.nn_mul _ _ (O.nn_sq _) (O.nn_sq _)) q
  refine le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩ (le_trans' K O.toCone _ _ _ m ⟨K.zero, O.nn_zero, ?_⟩)
  · unfold p4; lib_ring
  · show K.add (K.mul (p4 K (ivn K inv kz p)) (K.mul K.one K.one)) K.zero = p4 K (iv K inv (nrm (kz p)))
    show K.add (K.mul (p4 K (inv (castN K (nrm (kz p))))) (K.mul K.one K.one)) K.zero = p4 K (inv (castN K (nrm (kz p))))
    unfold p4; lib_ring

include mul_inv h10 in
theorem pt8w_le (kz : I → Mode) (h1 : ∀ p, 1 ≤ nrm (kz p)) (p : I) :
    Le K O.toCone (K.mul (K.mul (p4 K (ivn K inv kz p)) (p4 K (ivn K inv kz p))) (K.mul (wt K kz p) (wt K kz p)))
      (K.mul (k9 K) (f4 K inv (nrm (kz p)))) := by
  have e := nn_ivn K O inv mul_inv h10 kz h1 p
  have w3 := dot_le_3nrm K O (kz p)
  have hw : O.nn (wt K kz p) := dot3_nn K O.toCone _
  have w9 := TruncRate.mm K O _ _ _ _ hw (O.nn_add _ _ (O.nn_add _ _ (O.nn_sq _) (O.nn_sq _)) (O.nn_sq _)) w3 w3
  have m := le_mul_nn K O.toCone (K.mul (p4 K (ivn K inv kz p)) (p4 K (ivn K inv kz p))) _ _ (O.nn_sq _) w9
  refine le_trans' K O.toCone _ _ _ m ⟨K.zero, O.nn_zero, ?_⟩
  show K.add (K.mul (K.mul (p4 K (ivn K inv kz p)) (p4 K (ivn K inv kz p)))
      (K.mul (K.add (K.add (K.mul (nn K kz p) (nn K kz p)) (K.mul (nn K kz p) (nn K kz p))) (K.mul (nn K kz p) (nn K kz p)))
        (K.add (K.add (K.mul (nn K kz p) (nn K kz p)) (K.mul (nn K kz p) (nn K kz p))) (K.mul (nn K kz p) (nn K kz p))))) K.zero
    = K.mul (k9 K) (p4 K (ivn K inv kz p))
  unfold p4 k9
  generalize nn K kz p = n at e
  generalize ivn K inv kz p = v at e
  calc _ = K.mul (K.mul (K.add (K.add K.one K.one) K.one) (K.add (K.add K.one K.one) K.one))
        (K.mul (K.mul (K.mul v v) (K.mul v v)) (K.mul (K.mul (K.mul n v) (K.mul n v)) (K.mul (K.mul n v) (K.mul n v)))) := by lib_ring
    _ = _ := by rw [e]; lib_ring

include mul_inv h10 in
theorem S0h_le (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) :
    Le K O.toCone (lsum K (fun p => K.mul (p4 K (ivn K inv kz p)) (p4 K (ivn K inv kz p))) l) (castN K 135) := by
  have a := lsum_le K O.toCone _ _ (fun p => pt8_le4 K O inv mul_inv h10 kz h1 p) l
  rw [lsum_norms K (f4 K inv) kz l] at a
  exact le_trans' K O.toCone _ _ _ a (lattice_bound K O inv mul_inv h10 (l.map kz) (pw_map kz l hd)
    (fun k hk => by have ⟨q, _, e⟩ := mem_map_inv kz k l hk; rw [← e]; exact h1 q) M
    (fun k hk => by have ⟨q, hq, e⟩ := mem_map_inv kz k l hk; rw [← e]; exact hM q hq))

include mul_inv h10 in
theorem S1h_le (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) :
    Le K O.toCone (lsum K (fun p => K.mul (K.mul (p4 K (ivn K inv kz p)) (p4 K (ivn K inv kz p))) (K.mul (wt K kz p) (wt K kz p))) l)
      (K.mul (k9 K) (castN K 135)) := by
  have a := lsum_le K O.toCone _ _ (fun p => pt8w_le K O inv mul_inv h10 kz h1 p) l
  rw [lsum_mul_left, lsum_norms K (f4 K inv) kz l] at a
  exact le_trans' K O.toCone _ _ _ a (le_mul_nn K O.toCone _ _ _ (nn9 K O) (lattice_bound K O inv mul_inv h10 (l.map kz) (pw_map kz l hd)
    (fun k hk => by have ⟨q, _, e⟩ := mem_map_inv kz k l hk; rw [← e]; exact h1 q) M
    (fun k hk => by have ⟨q, hq, e⟩ := mem_map_inv kz k l hk; rw [← e]; exact hM q hq)))

theorem Z_le_B (kz : I → Mode) (h1 : ∀ p, 1 ≤ nrm (kz p)) (l : List I) (a : I → V3 R) :
    Le K O.toCone (lsum K (fun p => K.mul (wt K kz p) (dot3 K (a p) (a p))) l)
      (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (wt K kz p)) (dot3 K (a p) (a p))) l) := by
  refine lsum_le K O.toCone _ _ (fun p => ?_) l
  have c1 := RatModel.cast_mono K O.toCone 1 _ (h1 p)
  have one1 : castN K 1 = K.one := by show K.add K.one K.zero = K.one; lib_ring
  rw [one1] at c1
  have sq := EnstLocal.sq_mono K O _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_cast K O.toCone _) c1
  have w1 := le_trans' K O.toCone _ _ _ sq (nrm_le_dot K O.toCone (kz p))
  rw [show K.mul K.one K.one = K.one by lib_ring] at w1
  cases w1 with
  | intro d hd =>
    refine ⟨K.mul (K.mul (K.mul (wt K kz p) d) (K.add (K.add K.one K.one) d)) (dot3 K (a p) (a p)),
      O.nn_mul _ _ (O.nn_mul _ _ (O.nn_mul _ _ (dot3_nn K O.toCone _) hd.1)
        (O.nn_add _ _ (O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)) hd.1)) (dot3_nn K O.toCone _), ?_⟩
    have hw : wt K kz p = K.add K.one d := hd.2.symm
    rw [hw]; lib_ring

def c3 : R := K.mul (k8 K) (K.add (K.mul (k9 K) (castN K 135)) (castN K 135))

theorem Bform (kz : I → Mode) (l : List I) (a : I → V3 R) :
    lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (wt K kz p)) (dot3 K (a p) (a p))) l
      = lsum K (fun p => K.mul (K.mul (wt K kz p) (K.mul (wt K kz p) (wt K kz p))) (dot3 K (a p) (a p))) l :=
  lsum_ext K _ _ (fun p => by lib_ring) l

include mul_inv h10 in
/-- small-data global H³ bound, uniform in the truncation -/
theorem h3_global (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1)
    (ι h ν : R) (hh : O.nn h) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (a N : Nat → I → V3 R)
    (hN : ∀ t, Le K O.toCone (lsum K (fun r => K.mul (K.mul (wt K kz r) (wt K kz r)) (dot3 K (N t r) (N t r))) l)
      (lsum K (fun r => K.mul (K.mul (wt K kz r) (wt K kz r)) (dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r))) l))
    (hs : ∀ t r, Step K h ν (wt K kz r) (a (t + 1) r) (a t r) (N t r))
    (small : Le K O.toCone (K.mul (K.mul (c3 K) (K.mul ι ι))
      (Q K ν h (fun t => lsum K (fun p => K.mul (K.mul (wt K kz p) (K.mul (wt K kz p) (wt K kz p))) (dot3 K (a t p) (a t p))) l)
        (fun t => lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (K.mul (wt K kz p) (wt K kz p))) (dot3 K (a t p) (a t p))) l) 0))
      (K.mul ν (K.mul ν ν))) (t : Nat) :
    Le K O.toCone (Q K ν h (fun t => lsum K (fun p => K.mul (K.mul (wt K kz p) (K.mul (wt K kz p) (wt K kz p))) (dot3 K (a t p) (a t p))) l)
        (fun t => lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (K.mul (wt K kz p) (wt K kz p))) (dot3 K (a t p) (a t p))) l) t)
      (Q K ν h (fun t => lsum K (fun p => K.mul (K.mul (wt K kz p) (K.mul (wt K kz p) (wt K kz p))) (dot3 K (a t p) (a t p))) l)
        (fun t => lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (K.mul (wt K kz p) (wt K kz p))) (dot3 K (a t p) (a t p))) l) 0) := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have n135 : O.nn (castN K 135) := RatModel.nn_cast K O.toCone 135
  have nc3 : O.nn (c3 K) := O.nn_mul _ _ (nn8 K O) (O.nn_add _ _ (O.nn_mul _ _ (nn9 K O) n135) n135)
  have hc : O.nn (K.mul (c3 K) (K.mul ι ι)) := O.nn_mul _ _ nc3 (O.nn_sq ι)
  refine q_le K O ν h _ _ _ hν hν0 hh hc
    (fun t => lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_mul _ _ (hw p) (O.nn_sq _)) (dot3_nn K O.toCone _)) l)
    (fun t => lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_mul _ _ (O.nn_sq _) (O.nn_sq _)) (dot3_nn K O.toCone _)) l) ?_ small t
  intro s
  have st := enst_stepV K O.toCone l h ν hh hν (wt K kz) (fun r => K.mul (wt K kz r) (wt K kz r)) hw (fun r => O.nn_sq _)
    (a (s + 1)) (a s) (N s) (hs s)
  have fh := force_h3 K O inv mul_inv h10 l kz hd h1 ι (a s)
  have hS0 := S0h_le K O inv mul_inv h10 l kz hd h1 M hM
  have hS1 := S1h_le K O inv mul_inv h10 l kz hd h1 M hM
  have hZB := Z_le_B K O kz h1 l (a s)
  rw [Bform K kz l (a s)] at hZB fh
  have nB : O.nn (lsum K (fun p => K.mul (K.mul (wt K kz p) (K.mul (wt K kz p) (wt K kz p))) (dot3 K (a s p) (a s p))) l) :=
    lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_mul _ _ (hw p) (O.nn_sq _)) (dot3_nn K O.toCone _)) l
  have nB4 : O.nn (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (K.mul (wt K kz p) (wt K kz p))) (dot3 K (a s p) (a s p))) l) :=
    lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_mul _ _ (O.nn_sq _) (O.nn_sq _)) (dot3_nn K O.toCone _)) l
  have nS1 : O.nn (lsum K (fun p => K.mul (K.mul (p4 K (ivn K inv kz p)) (p4 K (ivn K inv kz p))) (K.mul (wt K kz p) (wt K kz p))) l) :=
    lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_sq _) (O.nn_sq _)) l
  have i1 := TruncRate.mm K O _ _ _ _ nS1 nB hS1 hZB
  have i2 := ForceSob.le_mul_right' K O.toCone hS0 nB
  have inner := le_mul_nn K O.toCone _ _ _ (nn8 K O) (le_add' K O.toCone _ _ _ _ i1 i2)
  have b1 := le_trans' K O.toCone _ _ _ (hN s) fh
  have b2 := le_trans' K O.toCone _ _ _ b1 (le_mul_nn K O.toCone _ _ _ (O.nn_sq ι) (le_mul_nn K O.toCone _ _ _ nB4 inner))
  have hb := le_mul_nn K O.toCone h _ _ hh b2
  have st2 := le_trans' K O.toCone _ _ _ st (le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone _) hb)
  refine le_trans' K O.toCone _ _ _ st2 ⟨K.zero, O.nn_zero, ?_⟩
  unfold c3
  generalize lsum K (fun p => K.mul (K.mul (wt K kz p) (K.mul (wt K kz p) (wt K kz p))) (dot3 K (a s p) (a s p))) l = Bs
  generalize lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (K.mul (wt K kz p) (wt K kz p))) (dot3 K (a s p) (a s p))) l = B4
  generalize castN K 135 = c
  generalize k8 K = e8
  generalize k9 K = e9
  lib_ring

end Gen

end EnstH3

#print axioms EnstH3.nn9
#print axioms EnstH3.nn8
#print axioms EnstH3.pt8_le4
#print axioms EnstH3.pt8w_le
#print axioms EnstH3.S0h_le
#print axioms EnstH3.S1h_le
#print axioms EnstH3.Z_le_B
#print axioms EnstH3.Bform
#print axioms EnstH3.h3_global
