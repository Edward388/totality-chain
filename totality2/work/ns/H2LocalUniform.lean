/-
  ns/H2LocalUniform.lean — T37 (goal G859c2c, piece b): the H² energy of the implicit-viscosity Galerkin scheme grows at
  most linearly while the enstrophy stays below Zb, uniformly in the truncation, over an ordered field. For integer
  modes (nonzero, distinct on l, |k|_∞ ≤ Mm + 2), a force with Σw|N|² ≤ Σw|Nl|², parameters e, D₁, D₂, D₃ ≥ 0 with
  16³Zb⁵ ≤ 9³·4e³D₁, 16Zb⁵ ≤ 9·4e³D₂, Zb³ ≤ 4eD₃ and ε = ι²(k₁e + k₂(e + 2·e)) ≤ ν²:
    h2_local_uniform   Z_s ≤ Zb for s < n  ⇒  νA_n + hεB_n ≤ νA_0 + hεB_0 + n·h·D,
      D = ι²(k₁(D₁ + 8Zb²) + k₂(D₂ + 2D₃)).
  EnstStepV.enst_stepV (the step), ForceAbsorb.force_absorb (the force), and the bounded form of H2Linear.

  Lean 4 core plus ns/ForceAbsorb, ns/H2Linear, ns/EnstStepV.
-/
import ns.ForceAbsorb
import ns.H2Linear
import ns.EnstStepV

namespace H2LocalUniform
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstGalerkin ForceTwoScale ForceSobW CastZAdd WeightH2 LatticeSum
  RootYoung AgmonAbsorb AgmonCollapse ForceAbsorb EnstStep EnstStepV

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

theorem q5_mono (x y : R) (hx : O.nn x) (hy : O.nn y) (h : Le K O.toCone x y) : Le K O.toCone (q5 K x) (q5 K y) := by
  have s2 := EnstLocal.sq_mono K O _ _ hx hy h
  have s4 := EnstLocal.sq_mono K O _ _ (O.nn_sq x) (O.nn_sq y) s2
  exact WeightedCS.le_mul_both' K O.toCone _ _ _ _ hx (O.nn_mul _ _ (O.nn_sq _) (O.nn_sq _)) h s4

/-- the bounded linear-growth lemma -/
theorem lin_upto (ν h ε D : R) (A B : Nat → R) (hh : O.nn h) (hB : ∀ s, O.nn (B s))
    (hε : Le K O.toCone ε (K.mul ν ν)) (n : Nat)
    (hs : ∀ s, s < n → Le K O.toCone (K.add (K.mul ν (A (s + 1))) (K.mul (K.mul h (K.mul ν ν)) (B (s + 1))))
      (K.add (H2Linear.En K ν h ε A B s) (K.mul h D))) :
    ∀ m, m ≤ n → Le K O.toCone (H2Linear.En K ν h ε A B m)
      (K.add (H2Linear.En K ν h ε A B 0) (K.mul (castN K m) (K.mul h D)))
  | 0, _ => ⟨K.zero, O.nn_zero, by
      show K.add (H2Linear.En K ν h ε A B 0) K.zero = K.add (H2Linear.En K ν h ε A B 0) (K.mul K.zero (K.mul h D)); lib_ring⟩
  | m + 1, hm => by
    have ih := lin_upto ν h ε D A B hh hB hε n hs m (Nat.le_of_succ_le hm)
    have m1 := le_mul_nn K O.toCone h _ _ hh (ForceSob.le_mul_right' K O.toCone hε (hB (m + 1)))
    have s1 : Le K O.toCone (H2Linear.En K ν h ε A B (m + 1))
        (K.add (K.mul ν (A (m + 1))) (K.mul (K.mul h (K.mul ν ν)) (B (m + 1)))) := by
      refine le_trans' K O.toCone _ _ _ ?_ (le_trans' K O.toCone _ _ _
        (le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone (K.mul ν (A (m + 1)))) m1) ?_)
      · apply H2Linear.le_eq K O; unfold H2Linear.En; lib_ring
      · apply H2Linear.le_eq K O; lib_ring
    have s2 := le_trans' K O.toCone _ _ _ s1 (hs m hm)
    have s3 := le_add' K O.toCone _ _ _ _ ih (le_refl' K O.toCone (K.mul h D))
    refine le_trans' K O.toCone _ _ _ (le_trans' K O.toCone _ _ _ s2 s3) ?_
    apply H2Linear.le_eq K O
    show K.add (K.add (H2Linear.En K ν h ε A B 0) (K.mul (castN K m) (K.mul h D))) (K.mul h D)
      = K.add (H2Linear.En K ν h ε A B 0) (K.mul (K.add K.one (castN K m)) (K.mul h D))
    lib_ring

include mul_inv h10 in
/-- **The H² energy grows at most linearly while Z ≤ Zb, uniformly in the truncation.** -/
theorem h2_local_uniform (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (Mm : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ Mm + 2)
    (ι h ν : R) (hh : O.nn h) (hν : O.nn ν) (a N : Nat → I → V3 R)
    (hN : ∀ t, Le K O.toCone (lsum K (fun r => K.mul (wt K kz r) (dot3 K (N t r) (N t r))) l)
      (lsum K (fun r => K.mul (wt K kz r) (dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r))) l))
    (hs : ∀ t r, Step K h ν (wt K kz r) (a (t + 1) r) (a t r) (N t r))
    (Zb e D1 D2 D3 : R) (hZb : O.nn Zb) (he : O.nn e) (hD1 : O.nn D1) (hD2 : O.nn D2) (hD3 : O.nn D3)
    (H1 : Le K O.toCone (K.mul (c3 K (castN K 16)) (q5 K Zb)) (K.mul (c3 K (castN K 9)) (K.mul (four K) (K.mul (c3 K e) D1))))
    (H2 : Le K O.toCone (K.mul (castN K 16) (q5 K Zb)) (K.mul (castN K 9) (K.mul (four K) (K.mul (c3 K e) D2))))
    (H3 : Le K O.toCone (c3 K Zb) (K.mul (four K) (K.mul e D3)))
    (hε : Le K O.toCone (K.mul (K.mul ι ι) (K.add (K.mul (k1 K (castN K 3) (castN K 9) (castN K 108)) e)
      (K.mul (k2 K (castN K 9) (castN K 108)) (K.add e (K.mul (castN K 2) e))))) (K.mul ν ν))
    (n : Nat) (hZ : ∀ s, s < n → Le K O.toCone (Zs K kz l (a s)) Zb) :
    Le K O.toCone (H2Linear.En K ν h (K.mul (K.mul ι ι) (K.add (K.mul (k1 K (castN K 3) (castN K 9) (castN K 108)) e)
        (K.mul (k2 K (castN K 9) (castN K 108)) (K.add e (K.mul (castN K 2) e))))) (fun s => As K kz l (a s)) (fun s => Bs K kz l (a s)) n)
      (K.add (H2Linear.En K ν h (K.mul (K.mul ι ι) (K.add (K.mul (k1 K (castN K 3) (castN K 9) (castN K 108)) e)
        (K.mul (k2 K (castN K 9) (castN K 108)) (K.add e (K.mul (castN K 2) e))))) (fun s => As K kz l (a s)) (fun s => Bs K kz l (a s)) 0)
        (K.mul (castN K n) (K.mul h (K.mul (K.mul ι ι)
          (K.add (K.mul (k1 K (castN K 3) (castN K 9) (castN K 108)) (K.add D1 (K.mul (c3 K (castN K 2)) (K.mul Zb Zb))))
            (K.mul (k2 K (castN K 9) (castN K 108)) (K.add D2 (K.mul (castN K 2) D3)))))))) := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have nBs : ∀ s, O.nn (Bs K kz l (a s)) := fun s =>
    lsum_nn K O.toCone _ (fun q => O.nn_mul _ _ (O.nn_mul _ _ (O.nn_sq _) (dot3_nn K O.toCone _)) (dot3_nn K O.toCone _)) l
  refine lin_upto K O ν h _ _ (fun s => As K kz l (a s)) (fun s => Bs K kz l (a s)) hh nBs hε n ?_ n (Nat.le_refl n)
  intro s hsn
  have nZ : O.nn (Zs K kz l (a s)) :=
    lsum_nn K O.toCone _ (fun q => O.nn_mul _ _ (dot3_nn K O.toCone _) (dot3_nn K O.toCone _)) l
  have hZs := hZ s hsn
  have n16 := RatModel.nn_cast K O.toCone 16
  have n9 := RatModel.nn_cast K O.toCone 9
  have q5m := q5_mono K O _ _ nZ hZb hZs
  have H1' := le_trans' K O.toCone _ _ _ (le_mul_nn K O.toCone (c3 K (castN K 16)) _ _ (O.nn_mul _ _ (O.nn_sq _) n16) q5m) H1
  have H2' := le_trans' K O.toCone _ _ _ (le_mul_nn K O.toCone _ _ _ n16 q5m) H2
  have H3' := le_trans' K O.toCone _ _ _ (cube_mono K O _ _ nZ hZb hZs) H3
  have F := force_absorb K O inv mul_inv h10 l kz hd h1 ι (a s) Mm hM e D1 e D2 e D3 he hD1 he hD2 he hD3 H1' H2' H3'
  have st := enst_stepV K O.toCone l h ν hh hν (wt K kz) (wt K kz) hw hw (a (s + 1)) (a s) (N s) (hs s)
  -- Z_s² ≤ Zb² inside the force bound
  have z2 := EnstLocal.sq_mono K O _ _ nZ hZb hZs
  have nk1 : O.nn (k1 K (castN K 3) (castN K 9) (castN K 108)) := by
    unfold k1 two
    exact O.nn_mul _ _ (O.nn_add _ _ (RatModel.nn_one' K O.toCone) n9)
      (O.nn_mul _ _ (O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone))
        (O.nn_mul _ _ (RatModel.nn_cast K O.toCone 3)
          (O.nn_add _ _ (RatModel.nn_cast K O.toCone 108) (RatModel.nn_cast K O.toCone 108))))
  have n8 : O.nn (c3 K (castN K 2)) := O.nn_mul _ _ (O.nn_sq _) (RatModel.nn_cast K O.toCone 2)
  have z8 := le_mul_nn K O.toCone (c3 K (castN K 2)) _ _ n8 z2
  have g1 := le_mul_nn K O.toCone _ _ _ nk1
    (le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone (K.add (K.mul e (Bs K kz l (a s))) D1)) z8)
  have G := le_mul_nn K O.toCone _ _ _ (O.nn_sq ι)
    (le_add' K O.toCone _ _ _ _ g1 (le_refl' K O.toCone (K.mul (k2 K (castN K 9) (castN K 108))
      (K.add (K.add (K.mul e (Bs K kz l (a s))) D2) (K.mul (castN K 2) (K.add (K.mul e (Bs K kz l (a s))) D3))))))
  have Fs := le_trans' K O.toCone _ _ _ (hN s) (le_trans' K O.toCone _ _ _ F G)
  have Fh := le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone (K.mul ν (As K kz l (a s)))) (le_mul_nn K O.toCone _ _ _ hh Fs)
  refine le_trans' K O.toCone _ _ _ (le_trans' K O.toCone _ _ _ st Fh) ?_
  apply H2Linear.le_eq K O
  unfold H2Linear.En
  show _ = K.add (K.add (K.mul ν (As K kz l (a s))) (K.mul (K.mul h (K.mul (K.mul ι ι)
      (K.add (K.mul (k1 K (castN K 3) (castN K 9) (castN K 108)) e) (K.mul (k2 K (castN K 9) (castN K 108)) (K.add e (K.mul (castN K 2) e))))))
      (Bs K kz l (a s)))) (K.mul h (K.mul (K.mul ι ι)
          (K.add (K.mul (k1 K (castN K 3) (castN K 9) (castN K 108)) (K.add D1 (K.mul (c3 K (castN K 2)) (K.mul Zb Zb))))
            (K.mul (k2 K (castN K 9) (castN K 108)) (K.add D2 (K.mul (castN K 2) D3))))))
  unfold ForceAbsorb.As ForceAbsorb.Bs
  lib_ring

end Gen

end H2LocalUniform

#print axioms H2LocalUniform.q5_mono
#print axioms H2LocalUniform.lin_upto
#print axioms H2LocalUniform.h2_local_uniform
