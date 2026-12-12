/-
  ns/EnstProj.lean — T37 cycle 981 (goal G643): the global small-data enstrophy bound for any force N_t whose energy is
  at most that of the Galerkin force (enst_global_gen), in particular for the Leray-projected force
  P_r N_r = N_r − (k_r·N_r) κ_r k_r with κ_r |k_r|² = 1 (enst_proj, via LerayProj3.proj_le). Scheme:
  (1 + hν|k_r|²) a^{t+1}_r = a^t_r + h P_r N_r(a^t); if 135ι²(νZ_0 + hν²A_0) ≤ ν³ then νZ_t + hν²A_t stays below
  its initial value for every t, uniformly in the truncation.

  Lean 4 core plus ns/EnstGalerkin, ns/LerayProj3.
-/
import ns.EnstGalerkin
import ns.LerayProj3

namespace EnstProj
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGlobal EnstGalerkin LerayProj LerayProj3

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
theorem enst_global_gen (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1)
    (ι h ν : R) (hh : O.nn h) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (a : Nat → I → V3 R) (N : Nat → I → V3 R)
    (hN : ∀ t, Le K O.toCone (lsum K (fun r => dot3 K (N t r) (N t r)) l)
      (lsum K (fun r => dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)) l))
    (hs : ∀ t r, Step K h ν (wt K kz r) (a (t + 1) r) (a t r) (N t r))
    (small : Le K O.toCone (K.mul (K.mul (castN K 135) (K.mul ι ι)) (Q K ν h (Zs K l kz a) (As K l kz a) 0)) (K.mul ν (K.mul ν ν)))
    (t : Nat) :
    Le K O.toCone (Q K ν h (Zs K l kz a) (As K l kz a) t) (Q K ν h (Zs K l kz a) (As K l kz a) 0) := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have hZ : ∀ t, O.nn (Zs K l kz a t) := fun t =>
    lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (hw r) (dot3_nn K O.toCone _)) l
  have hA : ∀ t, O.nn (As K l kz a t) := fun t =>
    lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (O.nn_sq _) (dot3_nn K O.toCone _)) l
  have hc : O.nn (K.mul (castN K 135) (K.mul ι ι)) := O.nn_mul _ _ (RatModel.nn_cast K O.toCone 135) (O.nn_sq ι)
  refine q_le K O ν h _ (Zs K l kz a) (As K l kz a) hν hν0 hh hc hZ hA ?_ small t
  intro s
  -- one step: νZ' + hν²A' ≤ νZ + hB
  have st := enst_step K O.toCone l h ν hh hν (wt K kz) hw (a (s + 1)) (a s) _ (hs s)
  -- B ≤ ι² H (135 Z),  H ≤ A
  have fu := force_uniform K O inv mul_inv h10 l kz hd h1 M hM ι (kv K kz) (a s) (a s)
  have hH : Le K O.toCone (lsum K (fun p => K.mul (K.mul (mu K kz p) (mu K kz p)) (dot3 K (a s p) (a s p))) l)
      (As K l kz a s) :=
    lsum_le K O.toCone _ _ (fun p => le_mul_right' K O.toCone (nrm4_le K O.toCone (kz p)) (dot3_nn K O.toCone _)) l
  have hZn := hZ s
  have hb : Le K O.toCone (lsum K (fun r => dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a s) (a s) r)
      (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a s) (a s) r)) l)
      (K.mul (K.mul (castN K 135) (K.mul ι ι)) (K.mul (As K l kz a s) (Zs K l kz a s))) := by
    have m1 := le_mul_right' K O.toCone hH (O.nn_mul _ _ (RatModel.nn_cast K O.toCone 135) hZn)
    have m2 := le_mul_nn K O.toCone (K.mul ι ι) _ _ (O.nn_sq ι) m1
    have t2 := le_trans' K O.toCone _ _ _ fu m2
    have e : K.mul (K.mul ι ι) (K.mul (As K l kz a s) (K.mul (castN K 135) (Zs K l kz a s)))
        = K.mul (K.mul (castN K 135) (K.mul ι ι)) (K.mul (As K l kz a s) (Zs K l kz a s)) := by lib_ring
    rw [e] at t2
    exact t2
  have hb := le_trans' K O.toCone _ _ _ (hN s) hb
  have hb2 := le_mul_nn K O.toCone h _ _ hh hb
  have st2 := le_trans' K O.toCone _ _ _ st (le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone _) hb2)
  have e2 : K.mul h (K.mul (K.mul (castN K 135) (K.mul ι ι)) (K.mul (As K l kz a s) (Zs K l kz a s)))
      = K.mul (K.mul h (K.mul (castN K 135) (K.mul ι ι))) (K.mul (As K l kz a s) (Zs K l kz a s)) := by lib_ring
  rw [e2] at st2
  exact st2


include mul_inv h10 in
theorem enst_proj (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1)
    (ι h ν : R) (hh : O.nn h) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (a : Nat → I → V3 R)
    (κ : I → R) (hκn : ∀ r, O.nn (κ r)) (hκ : ∀ r, K.mul (dot3 K (kv K kz r) (kv K kz r)) (κ r) = K.one)
    (hs : ∀ t r, Step K h ν (wt K kz r) (a (t + 1) r) (a t r)
      (proj K (κ r) (kv K kz r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)))
    (small : Le K O.toCone (K.mul (K.mul (castN K 135) (K.mul ι ι)) (Q K ν h (Zs K l kz a) (As K l kz a) 0)) (K.mul ν (K.mul ν ν)))
    (t : Nat) :
    Le K O.toCone (Q K ν h (Zs K l kz a) (As K l kz a) t) (Q K ν h (Zs K l kz a) (As K l kz a) 0) :=
  enst_global_gen K O inv mul_inv h10 l kz hd h1 M hM ι h ν hh hν hν0 a
    (fun t r => proj K (κ r) (kv K kz r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r))
    (fun _ => lsum_le K O.toCone _ _ (fun r => proj_le K O.toCone (κ r) (kv K kz r) _ (hκn r) (hκ r)) l)
    hs small t

end Gen

end EnstProj

#print axioms EnstProj.enst_global_gen
#print axioms EnstProj.enst_proj
