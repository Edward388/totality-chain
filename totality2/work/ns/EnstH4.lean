/-
  ns/EnstH4.lean — T37 cycle 1105 (goal G717, piece b6): the small-data global H⁴ bound for the implicit-viscosity
  Galerkin scheme, uniform in the truncation, over an ordered field. With B₄ = Σ w⁴|a|², B₅ = Σ w⁵|a|² (w = |k|²):
    S0f_le / S1f_le   Σ_p |k_p|_∞^{−10} ≤ 135,  Σ_p |k_p|_∞^{−10} w_p³ ≤ 27·135
    Z_le_B4           Σ w|a|² ≤ Σ w⁴|a|²
    h4_global         c₄ι²(νB₄_0 + hν²B₅_0) ≤ ν³,  c₄ = 32(27·135 + 135)  ⇒  νB₄_t + hν²B₅_t ≤ νB₄_0 + hν²B₅_0
  (EnstStepV with V = w³, ForceH4 with u = v = a, then EnstGlobal.q_le with c = c₄ι²).

  Lean 4 core plus ns/ForceH4, ns/EnstH3, ns/EnstStepV, ns/EnstGlobal, ns/LatticeBound.
-/
import ns.ForceH4
import ns.EnstH3

namespace EnstH4
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstGalerkin ForceTwoScale ForceSobW CastZAdd WeightH2 LatticeSum
  LatticeBound LatticeStep ForceH3 Tri4 EnstStep EnstStepV EnstGlobal ForceH4 EnstH3

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

def k27 : R := K.mul (k9 K) (K.add (K.add K.one K.one) K.one)

theorem nn27 : O.nn (k27 K) :=
  O.nn_mul _ _ (nn9 K O) (O.nn_add _ _ (O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)) (RatModel.nn_one' K O.toCone))

include mul_inv h10 in
theorem pt10_le4 (kz : I → Mode) (h1 : ∀ p, 1 ≤ nrm (kz p)) (p : I) :
    Le K O.toCone (K.mul (q5 K (ivn K inv kz p)) (q5 K (ivn K inv kz p))) (f4 K inv (nrm (kz p))) := by
  have ⟨_, hle⟩ := ivn_le K O inv mul_inv h10 kz h1 p
  have one := RatModel.nn_one' K O.toCone
  have q := TruncRate.mm K O _ _ _ _ (O.nn_sq (ivn K inv kz p)) one hle hle
  have q' := TruncRate.mm K O _ _ _ _ (O.nn_mul _ _ (O.nn_sq _) (O.nn_sq _)) one q hle
  have m := le_mul_nn K O.toCone (p4 K (ivn K inv kz p)) _ _ (by unfold p4; exact O.nn_mul _ _ (O.nn_sq _) (O.nn_sq _)) q'
  refine le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩ (le_trans' K O.toCone _ _ _ m ⟨K.zero, O.nn_zero, ?_⟩)
  · unfold q5 p4; lib_ring
  · show K.add (K.mul (p4 K (inv (castN K (nrm (kz p))))) (K.mul (K.mul K.one K.one) K.one)) K.zero = p4 K (inv (castN K (nrm (kz p))))
    unfold p4; lib_ring

include mul_inv h10 in
theorem pt10w_le (kz : I → Mode) (h1 : ∀ p, 1 ≤ nrm (kz p)) (p : I) :
    Le K O.toCone (K.mul (K.mul (q5 K (ivn K inv kz p)) (q5 K (ivn K inv kz p))) (w3 K kz p))
      (K.mul (k27 K) (f4 K inv (nrm (kz p)))) := by
  have e := nn_ivn K O inv mul_inv h10 kz h1 p
  have w3' := dot_le_3nrm K O (kz p)
  have hw : O.nn (wt K kz p) := dot3_nn K O.toCone _
  have n3 : O.nn (K.add (K.add (K.mul (nn K kz p) (nn K kz p)) (K.mul (nn K kz p) (nn K kz p))) (K.mul (nn K kz p) (nn K kz p))) :=
    O.nn_add _ _ (O.nn_add _ _ (O.nn_sq _) (O.nn_sq _)) (O.nn_sq _)
  have w9 := TruncRate.mm K O _ _ _ _ hw n3 w3' w3'
  have w27 := TruncRate.mm K O _ _ _ _ (O.nn_sq _) n3 w9 w3'
  have m := le_mul_nn K O.toCone (K.mul (q5 K (ivn K inv kz p)) (q5 K (ivn K inv kz p))) _ _ (O.nn_sq _) w27
  refine le_trans' K O.toCone _ _ _ m ⟨K.zero, O.nn_zero, ?_⟩
  show K.add (K.mul (K.mul (q5 K (ivn K inv kz p)) (q5 K (ivn K inv kz p)))
      (K.mul (K.mul (K.add (K.add (K.mul (nn K kz p) (nn K kz p)) (K.mul (nn K kz p) (nn K kz p))) (K.mul (nn K kz p) (nn K kz p)))
        (K.add (K.add (K.mul (nn K kz p) (nn K kz p)) (K.mul (nn K kz p) (nn K kz p))) (K.mul (nn K kz p) (nn K kz p))))
        (K.add (K.add (K.mul (nn K kz p) (nn K kz p)) (K.mul (nn K kz p) (nn K kz p))) (K.mul (nn K kz p) (nn K kz p))))) K.zero
    = K.mul (k27 K) (p4 K (ivn K inv kz p))
  unfold q5 p4 k27 k9
  generalize nn K kz p = n at e
  generalize ivn K inv kz p = v at e
  calc _ = K.mul (K.mul (K.mul (K.add (K.add K.one K.one) K.one) (K.add (K.add K.one K.one) K.one)) (K.add (K.add K.one K.one) K.one))
        (K.mul (K.mul (K.mul v v) (K.mul v v)) (K.mul (K.mul (K.mul (K.mul n v) (K.mul n v)) (K.mul (K.mul n v) (K.mul n v))) (K.mul (K.mul n v) (K.mul n v)))) := by lib_ring
    _ = _ := by rw [e]; lib_ring

include mul_inv h10 in
theorem S0f_le (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) :
    Le K O.toCone (lsum K (fun p => K.mul (q5 K (ivn K inv kz p)) (q5 K (ivn K inv kz p))) l) (castN K 135) := by
  have a := lsum_le K O.toCone _ _ (fun p => pt10_le4 K O inv mul_inv h10 kz h1 p) l
  rw [lsum_norms K (f4 K inv) kz l] at a
  exact le_trans' K O.toCone _ _ _ a (lattice_bound K O inv mul_inv h10 (l.map kz) (pw_map kz l hd)
    (fun k hk => by have ⟨q, _, e⟩ := mem_map_inv kz k l hk; rw [← e]; exact h1 q) M
    (fun k hk => by have ⟨q, hq, e⟩ := mem_map_inv kz k l hk; rw [← e]; exact hM q hq))

include mul_inv h10 in
theorem S1f_le (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) :
    Le K O.toCone (lsum K (fun p => K.mul (K.mul (q5 K (ivn K inv kz p)) (q5 K (ivn K inv kz p))) (w3 K kz p)) l)
      (K.mul (k27 K) (castN K 135)) := by
  have a := lsum_le K O.toCone _ _ (fun p => pt10w_le K O inv mul_inv h10 kz h1 p) l
  rw [lsum_mul_left, lsum_norms K (f4 K inv) kz l] at a
  exact le_trans' K O.toCone _ _ _ a (le_mul_nn K O.toCone _ _ _ (nn27 K O) (lattice_bound K O inv mul_inv h10 (l.map kz) (pw_map kz l hd)
    (fun k hk => by have ⟨q, _, e⟩ := mem_map_inv kz k l hk; rw [← e]; exact h1 q) M
    (fun k hk => by have ⟨q, hq, e⟩ := mem_map_inv kz k l hk; rw [← e]; exact hM q hq)))

theorem Z_le_B4 (kz : I → Mode) (h1 : ∀ p, 1 ≤ nrm (kz p)) (l : List I) (a : I → V3 R) :
    Le K O.toCone (lsum K (fun p => K.mul (wt K kz p) (dot3 K (a p) (a p))) l)
      (lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (a p) (a p))) l) := by
  refine lsum_le K O.toCone _ _ (fun p => ?_) l
  have c1 := RatModel.cast_mono K O.toCone 1 _ (h1 p)
  have one1 : castN K 1 = K.one := by show K.add K.one K.zero = K.one; lib_ring
  rw [one1] at c1
  have sq := EnstLocal.sq_mono K O _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_cast K O.toCone _) c1
  have w1 := le_trans' K O.toCone _ _ _ sq (nrm_le_dot K O.toCone (kz p))
  rw [show K.mul K.one K.one = K.one by lib_ring] at w1
  have hw : O.nn (wt K kz p) := dot3_nn K O.toCone _
  cases w1 with
  | intro d hd =>
    refine ⟨K.mul (K.mul (K.mul (wt K kz p) d) (K.add (K.add (K.mul (wt K kz p) (wt K kz p)) (wt K kz p)) K.one)) (dot3 K (a p) (a p)),
      O.nn_mul _ _ (O.nn_mul _ _ (O.nn_mul _ _ hw hd.1)
        (O.nn_add _ _ (O.nn_add _ _ (O.nn_sq _) hw) (RatModel.nn_one' K O.toCone))) (dot3_nn K O.toCone _), ?_⟩
    unfold w3
    have hw' : wt K kz p = K.add K.one d := hd.2.symm
    rw [hw']; lib_ring

def c4 : R := K.mul (k32 K) (K.add (K.mul (k27 K) (castN K 135)) (castN K 135))

theorem B5form (kz : I → Mode) (l : List I) (a : I → V3 R) :
    lsum K (fun p => K.mul (K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (K.mul (wt K kz p) (wt K kz p))) (wt K kz p)) (dot3 K (a p) (a p))) l
      = lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (w3 K kz p)) (dot3 K (a p) (a p))) l :=
  lsum_ext K _ _ (fun p => by unfold w3; lib_ring) l

theorem B4form (kz : I → Mode) (l : List I) (a : I → V3 R) :
    lsum K (fun p => K.mul (K.mul (w3 K kz p) (wt K kz p)) (dot3 K (a p) (a p))) l
      = lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (a p) (a p))) l :=
  lsum_ext K _ _ (fun p => by lib_ring) l

include mul_inv h10 in
/-- small-data global H⁴ bound, uniform in the truncation -/
theorem h4_global (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1)
    (ι h ν : R) (hh : O.nn h) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (a N : Nat → I → V3 R)
    (hN : ∀ t, Le K O.toCone (lsum K (fun r => K.mul (w3 K kz r) (dot3 K (N t r) (N t r))) l)
      (lsum K (fun r => K.mul (w3 K kz r) (dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r))) l))
    (hs : ∀ t r, Step K h ν (wt K kz r) (a (t + 1) r) (a t r) (N t r))
    (small : Le K O.toCone (K.mul (K.mul (c4 K) (K.mul ι ι))
      (Q K ν h (fun t => lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (a t p) (a t p))) l)
        (fun t => lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (w3 K kz p)) (dot3 K (a t p) (a t p))) l) 0))
      (K.mul ν (K.mul ν ν))) (t : Nat) :
    Le K O.toCone (Q K ν h (fun t => lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (a t p) (a t p))) l)
        (fun t => lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (w3 K kz p)) (dot3 K (a t p) (a t p))) l) t)
      (Q K ν h (fun t => lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (a t p) (a t p))) l)
        (fun t => lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (w3 K kz p)) (dot3 K (a t p) (a t p))) l) 0) := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have hw3 : ∀ r, O.nn (w3 K kz r) := fun r => O.nn_mul _ _ (O.nn_sq _) (hw r)
  have n135 : O.nn (castN K 135) := RatModel.nn_cast K O.toCone 135
  have nc4 : O.nn (c4 K) := O.nn_mul _ _ (nn32 K O) (O.nn_add _ _ (O.nn_mul _ _ (nn27 K O) n135) n135)
  have hc : O.nn (K.mul (c4 K) (K.mul ι ι)) := O.nn_mul _ _ nc4 (O.nn_sq ι)
  refine q_le K O ν h _ _ _ hν hν0 hh hc
    (fun t => lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_mul _ _ (hw p) (hw3 p)) (dot3_nn K O.toCone _)) l)
    (fun t => lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_mul _ _ (O.nn_sq _) (hw3 p)) (dot3_nn K O.toCone _)) l) ?_ small t
  intro s
  have st := enst_stepV K O.toCone l h ν hh hν (wt K kz) (w3 K kz) hw hw3 (a (s + 1)) (a s) (N s) (hs s)
  have fh := force_h4 K O inv mul_inv h10 l kz hd h1 ι (a s) (a s)
  rw [B5form K kz l (a s), B4form K kz l (a s)] at fh
  have hS0 := S0f_le K O inv mul_inv h10 l kz hd h1 M hM
  have hS1 := S1f_le K O inv mul_inv h10 l kz hd h1 M hM
  have hZB := Z_le_B4 K O kz h1 l (a s)
  have nB4 : O.nn (lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (a s p) (a s p))) l) :=
    lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_mul _ _ (hw p) (hw3 p)) (dot3_nn K O.toCone _)) l
  have nB5 : O.nn (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (w3 K kz p)) (dot3 K (a s p) (a s p))) l) :=
    lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_mul _ _ (O.nn_sq _) (hw3 p)) (dot3_nn K O.toCone _)) l
  have nS1 : O.nn (lsum K (fun p => K.mul (K.mul (q5 K (ivn K inv kz p)) (q5 K (ivn K inv kz p))) (w3 K kz p)) l) :=
    lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_sq _) (hw3 p)) l
  have i1 := TruncRate.mm K O _ _ _ _ nS1 nB4 hS1 hZB
  have i2 := ForceSob.le_mul_right' K O.toCone hS0 nB4
  have inner := le_mul_nn K O.toCone _ _ _ (nn32 K O) (le_add' K O.toCone _ _ _ _ i1 i2)
  have b1 := le_trans' K O.toCone _ _ _ (hN s) fh
  have b2 := le_trans' K O.toCone _ _ _ b1 (le_mul_nn K O.toCone _ _ _ (O.nn_sq ι) (le_mul_nn K O.toCone _ _ _ nB5 inner))
  have hb := le_mul_nn K O.toCone h _ _ hh b2
  have st2 := le_trans' K O.toCone _ _ _ st (le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone _) hb)
  refine le_trans' K O.toCone _ _ _ st2 ⟨K.zero, O.nn_zero, ?_⟩
  unfold c4
  generalize lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (a s p) (a s p))) l = B4
  generalize lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (w3 K kz p)) (dot3 K (a s p) (a s p))) l = B5
  generalize castN K 135 = c
  generalize k32 K = e32
  generalize k27 K = e27
  lib_ring

end Gen

end EnstH4

#print axioms EnstH4.nn27
#print axioms EnstH4.pt10_le4
#print axioms EnstH4.pt10w_le
#print axioms EnstH4.S0f_le
#print axioms EnstH4.S1f_le
#print axioms EnstH4.Z_le_B4
#print axioms EnstH4.B5form
#print axioms EnstH4.B4form
#print axioms EnstH4.h4_global
