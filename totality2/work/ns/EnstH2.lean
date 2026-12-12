/-
  ns/EnstH2.lean — T37 cycle 1069 (goal G656b, piece iv-c): the small-data global H² bound for the implicit-viscosity
  Galerkin scheme, uniform in the truncation, over an ordered field. With A = Σ w²|a|², B = Σ w³|a|² (w = |k|²):
    S0_le / S1_le   Σ_p |k_p|_∞^{−6} ≤ 135,  Σ_p |k_p|_∞^{−6} w_p ≤ 3·135
    Z_le_A          Σ w|a|² ≤ Σ w²|a|²   (w ≥ 1 on nonzero integer modes)
    h2_global       cH·ι²(νA_0 + hν²B_0) ≤ ν³,  cH = 2·3·135 + 2·135 = 1080  ⇒  νA_t + hν²B_t ≤ νA_0 + hν²B_0 for every t
  (EnstStepV with V = w, ForceH2, then EnstGlobal.q_le with c = 1080ι²).

  Lean 4 core plus ns/ForceH2, ns/EnstStepV, ns/EnstGlobal, ns/LatticeBound, ns/ForceUniform (lsum_norms).
-/
import ns.ForceH2
import ns.EnstStepV

namespace EnstH2
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstGalerkin ForceTwoScale ForceSobW CastZAdd WeightH2 LatticeSum
  LatticeBound ForceH2 EnstStep EnstStepV EnstGlobal

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
theorem pt6_le4 (kz : I → Mode) (h1 : ∀ p, 1 ≤ nrm (kz p)) (p : I) :
    Le K O.toCone (K.mul (cube3 K (ivn K inv kz p)) (cube3 K (ivn K inv kz p))) (f4 K inv (nrm (kz p))) := by
  have ⟨hi, hle⟩ := ivn_le K O inv mul_inv h10 kz h1 p
  have h4 : O.nn (K.mul (K.mul (ivn K inv kz p) (ivn K inv kz p)) (K.mul (ivn K inv kz p) (ivn K inv kz p))) :=
    O.nn_mul _ _ (O.nn_sq _) (O.nn_sq _)
  have m := le_mul_nn K O.toCone _ _ _ h4 hle
  have e1 : K.mul (cube3 K (ivn K inv kz p)) (cube3 K (ivn K inv kz p))
      = K.mul (K.mul (K.mul (ivn K inv kz p) (ivn K inv kz p)) (K.mul (ivn K inv kz p) (ivn K inv kz p)))
          (K.mul (ivn K inv kz p) (ivn K inv kz p)) := by unfold cube3; lib_ring
  rw [e1]
  refine le_trans' K O.toCone _ _ _ m ⟨K.zero, O.nn_zero, ?_⟩
  show K.add (K.mul _ K.one) K.zero = K.mul (K.mul (inv (castN K (nrm (kz p)))) (inv (castN K (nrm (kz p)))))
    (K.mul (inv (castN K (nrm (kz p)))) (inv (castN K (nrm (kz p)))))
  show K.add (K.mul (K.mul (K.mul (inv (castN K (nrm (kz p)))) (inv (castN K (nrm (kz p)))))
    (K.mul (inv (castN K (nrm (kz p)))) (inv (castN K (nrm (kz p)))))) K.one) K.zero = _
  lib_ring

include mul_inv h10 in
theorem pt6w_le (kz : I → Mode) (h1 : ∀ p, 1 ≤ nrm (kz p)) (p : I) :
    Le K O.toCone (K.mul (K.mul (cube3 K (ivn K inv kz p)) (cube3 K (ivn K inv kz p))) (wt K kz p))
      (K.mul (K.add (K.add K.one K.one) K.one) (f4 K inv (nrm (kz p)))) := by
  have e := nn_ivn K O inv mul_inv h10 kz h1 p
  have hi := (ivn_le K O inv mul_inv h10 kz h1 p).1
  have w3 := dot_le_3nrm K O (kz p)
  have m := le_mul_nn K O.toCone (K.mul (cube3 K (ivn K inv kz p)) (cube3 K (ivn K inv kz p))) _ _ (O.nn_sq _) w3
  refine le_trans' K O.toCone _ _ _ m ⟨K.zero, O.nn_zero, ?_⟩
  show K.add (K.mul (K.mul (cube3 K (ivn K inv kz p)) (cube3 K (ivn K inv kz p)))
      (K.add (K.add (K.mul (nn K kz p) (nn K kz p)) (K.mul (nn K kz p) (nn K kz p))) (K.mul (nn K kz p) (nn K kz p)))) K.zero
    = K.mul (K.add (K.add K.one K.one) K.one) (K.mul (K.mul (ivn K inv kz p) (ivn K inv kz p)) (K.mul (ivn K inv kz p) (ivn K inv kz p)))
  unfold cube3
  generalize nn K kz p = n at e
  generalize ivn K inv kz p = v at e
  calc _ = K.mul (K.add (K.add K.one K.one) K.one) (K.mul (K.mul (K.mul v v) (K.mul v v)) (K.mul (K.mul n v) (K.mul n v))) := by lib_ring
    _ = _ := by rw [e]; lib_ring

include mul_inv h10 in
theorem S0_le (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) :
    Le K O.toCone (lsum K (fun p => K.mul (cube3 K (ivn K inv kz p)) (cube3 K (ivn K inv kz p))) l) (castN K 135) := by
  have a := lsum_le K O.toCone _ _ (fun p => pt6_le4 K O inv mul_inv h10 kz h1 p) l
  rw [lsum_norms K (f4 K inv) kz l] at a
  exact le_trans' K O.toCone _ _ _ a (lattice_bound K O inv mul_inv h10 (l.map kz) (pw_map kz l hd)
    (fun k hk => by have ⟨q, _, e⟩ := mem_map_inv kz k l hk; rw [← e]; exact h1 q) M
    (fun k hk => by have ⟨q, hq, e⟩ := mem_map_inv kz k l hk; rw [← e]; exact hM q hq))

include mul_inv h10 in
theorem S1_le (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) :
    Le K O.toCone (lsum K (fun p => K.mul (K.mul (cube3 K (ivn K inv kz p)) (cube3 K (ivn K inv kz p))) (wt K kz p)) l)
      (K.mul (K.add (K.add K.one K.one) K.one) (castN K 135)) := by
  have a := lsum_le K O.toCone _ _ (fun p => pt6w_le K O inv mul_inv h10 kz h1 p) l
  rw [lsum_mul_left, lsum_norms K (f4 K inv) kz l] at a
  refine le_trans' K O.toCone _ _ _ a (le_mul_nn K O.toCone _ _ _ ?_ (lattice_bound K O inv mul_inv h10 (l.map kz) (pw_map kz l hd)
    (fun k hk => by have ⟨q, _, e⟩ := mem_map_inv kz k l hk; rw [← e]; exact h1 q) M
    (fun k hk => by have ⟨q, hq, e⟩ := mem_map_inv kz k l hk; rw [← e]; exact hM q hq)))
  exact O.nn_add _ _ (O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)) (RatModel.nn_one' K O.toCone)

def cH : R := K.add (K.mul (K.add K.one K.one) (K.mul (K.add (K.add K.one K.one) K.one) (castN K 135)))
  (K.mul (K.add K.one K.one) (castN K 135))

theorem Z_le_A (kz : I → Mode) (h1 : ∀ p, 1 ≤ nrm (kz p)) (l : List I) (a : I → V3 R) :
    Le K O.toCone (lsum K (fun p => K.mul (wt K kz p) (dot3 K (a p) (a p))) l)
      (lsum K (fun p => K.mul (K.mul (wt K kz p) (wt K kz p)) (dot3 K (a p) (a p))) l) := by
  refine lsum_le K O.toCone _ _ (fun p => ?_) l
  have c1 := RatModel.cast_mono K O.toCone 1 _ (h1 p)
  have one1 : castN K 1 = K.one := by show K.add K.one K.zero = K.one; lib_ring
  rw [one1] at c1
  have sq := EnstLocal.sq_mono K O _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_cast K O.toCone _) c1
  have w1 := le_trans' K O.toCone _ _ _ sq (nrm_le_dot K O.toCone (kz p))
  rw [show K.mul K.one K.one = K.one by lib_ring] at w1
  cases w1 with
  | intro d hd =>
    refine ⟨K.mul (K.mul (wt K kz p) d) (dot3 K (a p) (a p)),
      O.nn_mul _ _ (O.nn_mul _ _ (dot3_nn K O.toCone _) hd.1) (dot3_nn K O.toCone _), ?_⟩
    have hw : wt K kz p = K.add K.one d := hd.2.symm
    rw [hw]; lib_ring

include mul_inv h10 in
/-- small-data global H² bound, uniform in the truncation -/
theorem h2_global (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1)
    (ι h ν : R) (hh : O.nn h) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (a N : Nat → I → V3 R)
    (hN : ∀ t, Le K O.toCone (lsum K (fun r => K.mul (wt K kz r) (dot3 K (N t r) (N t r))) l)
      (lsum K (fun r => K.mul (wt K kz r) (dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r))) l))
    (hs : ∀ t r, Step K h ν (wt K kz r) (a (t + 1) r) (a t r) (N t r))
    (small : Le K O.toCone (K.mul (K.mul (cH K) (K.mul ι ι))
      (Q K ν h (fun t => lsum K (fun p => K.mul (K.mul (wt K kz p) (wt K kz p)) (dot3 K (a t p) (a t p))) l)
        (fun t => lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (wt K kz p)) (dot3 K (a t p) (a t p))) l) 0))
      (K.mul ν (K.mul ν ν))) (t : Nat) :
    Le K O.toCone (Q K ν h (fun t => lsum K (fun p => K.mul (K.mul (wt K kz p) (wt K kz p)) (dot3 K (a t p) (a t p))) l)
        (fun t => lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (wt K kz p)) (dot3 K (a t p) (a t p))) l) t)
      (Q K ν h (fun t => lsum K (fun p => K.mul (K.mul (wt K kz p) (wt K kz p)) (dot3 K (a t p) (a t p))) l)
        (fun t => lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (wt K kz p)) (dot3 K (a t p) (a t p))) l) 0) := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have two : O.nn (K.add K.one K.one) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  have three : O.nn (K.add (K.add K.one K.one) K.one) := O.nn_add _ _ two (RatModel.nn_one' K O.toCone)
  have n135 : O.nn (castN K 135) := RatModel.nn_cast K O.toCone 135
  have ncH : O.nn (cH K) := O.nn_add _ _ (O.nn_mul _ _ two (O.nn_mul _ _ three n135)) (O.nn_mul _ _ two n135)
  have hc : O.nn (K.mul (cH K) (K.mul ι ι)) := O.nn_mul _ _ ncH (O.nn_sq ι)
  refine q_le K O ν h _ _ _ hν hν0 hh hc
    (fun t => lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_sq _) (dot3_nn K O.toCone _)) l)
    (fun t => lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_mul _ _ (O.nn_sq _) (hw p)) (dot3_nn K O.toCone _)) l) ?_ small t
  intro s
  have st := enst_stepV K O.toCone l h ν hh hν (wt K kz) (wt K kz) hw hw (a (s + 1)) (a s) (N s) (hs s)
  have fh := force_h2 K O inv mul_inv h10 l kz hd h1 ι (a s)
  have hS0 := S0_le K O inv mul_inv h10 l kz hd h1 M hM
  have hS1 := S1_le K O inv mul_inv h10 l kz hd h1 M hM
  have hZA := Z_le_A K O kz h1 l (a s)
  have nZ : O.nn (lsum K (fun q => K.mul (wt K kz q) (dot3 K (a s q) (a s q))) l) :=
    lsum_nn K O.toCone _ (fun q => O.nn_mul _ _ (hw q) (dot3_nn K O.toCone _)) l
  have nA : O.nn (lsum K (fun p => K.mul (K.mul (wt K kz p) (wt K kz p)) (dot3 K (a s p) (a s p))) l) :=
    lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_sq _) (dot3_nn K O.toCone _)) l
  have nB : O.nn (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (wt K kz p)) (dot3 K (a s p) (a s p))) l) :=
    lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_mul _ _ (O.nn_sq _) (hw p)) (dot3_nn K O.toCone _)) l
  have nS1 : O.nn (lsum K (fun p => K.mul (K.mul (cube3 K (ivn K inv kz p)) (cube3 K (ivn K inv kz p))) (wt K kz p)) l) :=
    lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_sq _) (hw p)) l
  have nS0 : O.nn (lsum K (fun p => K.mul (cube3 K (ivn K inv kz p)) (cube3 K (ivn K inv kz p))) l) :=
    lsum_nn K O.toCone _ (fun p => O.nn_sq _) l
  -- 2 S1 Z + 2 S0 A ≤ cH · A
  have i1 := TruncRate.mm K O _ _ _ _ nS1 nA hS1 hZA
  have i2 := ForceSob.le_mul_right' K O.toCone hS0 nA
  have inner := le_add' K O.toCone _ _ _ _ (le_mul_nn K O.toCone _ _ _ two i1) (le_mul_nn K O.toCone _ _ _ two i2)
  have b1 := le_trans' K O.toCone _ _ _ (hN s) fh
  have b2 := le_trans' K O.toCone _ _ _ b1 (le_mul_nn K O.toCone _ _ _ (O.nn_sq ι) (le_mul_nn K O.toCone _ _ _ nB inner))
  have hb := le_mul_nn K O.toCone h _ _ hh b2
  have st2 := le_trans' K O.toCone _ _ _ st (le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone _) hb)
  refine le_trans' K O.toCone _ _ _ st2 ⟨K.zero, O.nn_zero, ?_⟩
  unfold cH
  generalize lsum K (fun p => K.mul (K.mul (wt K kz p) (wt K kz p)) (dot3 K (a s p) (a s p))) l = As'
  generalize lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (wt K kz p)) (dot3 K (a s p) (a s p))) l = Bs
  generalize castN K 135 = c
  lib_ring

end Gen

end EnstH2

#print axioms EnstH2.pt6_le4
#print axioms EnstH2.pt6w_le
#print axioms EnstH2.S0_le
#print axioms EnstH2.S1_le
#print axioms EnstH2.Z_le_A
#print axioms EnstH2.h2_global
