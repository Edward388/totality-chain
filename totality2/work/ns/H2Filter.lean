/-
  ns/H2Filter.lean — T37 (goal G795-C3L-3c-4): the cutoff-uniform H² level of the truncated run on the enstrophy
  window, over an ordered field. H2LocalUniform.h2_local_uniform needs the force bounded by the full nonlinearity of
  the run itself; the truncated run b is driven by the filtered nonlinearity, which equals the full nonlinearity of
  the restricted field restr(b_t) (TruncError.restr_eq), whose Z and B are at most those of b_t.
    rhs_mono   the absorbed force bound is monotone in B and in Z²
    h2_force   h2_local_uniform with the force bounded by the full nonlinearity of a field u_t with
               Z(u_t) ≤ Z(a_t), B(u_t) ≤ B(a_t)
    h2_filter  for the truncated run b (Z_s(b) ≤ Zb for s < n):  νA_n + hεB_n ≤ νA_0 + hεB_0 + n·h·D,
               D = ι²(k₁(D₁ + 8Zb²) + k₂(D₂ + 2D₃)), with constants independent of the cutoff inN
  With LocalFilter.local_filter (Z_t(b) ≤ Zb on the window) this gives the level Ab of TailA.close_tail.

  Lean 4 core plus ns/H2LocalUniform, ns/LocalFilter.
-/
import ns.H2LocalUniform
import ns.LocalFilter

namespace H2Filter
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstGalerkin ForceTwoScale ForceSobW CastZAdd WeightH2 LatticeSum
  RootYoung AgmonAbsorb AgmonCollapse ForceAbsorb EnstStep EnstStepV H2LocalUniform TruncError

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

/-- The absorbed force bound is monotone in B and in Z². -/
theorem rhs_mono (ι e D1 D2 D3 Bu Ba z zb : R) (he : O.nn e)
    (hB : Le K O.toCone Bu Ba) (hz : Le K O.toCone (K.mul z z) (K.mul zb zb)) :
    Le K O.toCone
      (K.mul (K.mul ι ι)
        (K.add (K.mul (k1 K (castN K 3) (castN K 9) (castN K 108)) (K.add (K.add (K.mul e Bu) D1) (K.mul (c3 K (castN K 2)) (K.mul z z))))
          (K.mul (k2 K (castN K 9) (castN K 108)) (K.add (K.add (K.mul e Bu) D2) (K.mul (castN K 2) (K.add (K.mul e Bu) D3))))))
      (K.mul (K.mul ι ι)
        (K.add (K.mul (k1 K (castN K 3) (castN K 9) (castN K 108)) (K.add (K.add (K.mul e Ba) D1) (K.mul (c3 K (castN K 2)) (K.mul zb zb))))
          (K.mul (k2 K (castN K 9) (castN K 108)) (K.add (K.add (K.mul e Ba) D2) (K.mul (castN K 2) (K.add (K.mul e Ba) D3)))))) := by
  have n1 := RatModel.nn_one' K O.toCone
  have n9 := RatModel.nn_cast K O.toCone 9
  have n108 := RatModel.nn_cast K O.toCone 108
  have nk1 : O.nn (k1 K (castN K 3) (castN K 9) (castN K 108)) := by
    unfold k1 two
    exact O.nn_mul _ _ (O.nn_add _ _ n1 n9)
      (O.nn_mul _ _ (O.nn_add _ _ n1 n1) (O.nn_mul _ _ (RatModel.nn_cast K O.toCone 3) (O.nn_add _ _ n108 n108)))
  have nk2 : O.nn (k2 K (castN K 9) (castN K 108)) := by
    unfold k2 two
    exact O.nn_mul _ _ (O.nn_add _ _ n1 n9) (O.nn_mul _ _ (O.nn_add _ _ n1 n1) (O.nn_add _ _ n108 n108))
  have n8 : O.nn (c3 K (castN K 2)) := O.nn_mul _ _ (O.nn_sq _) (RatModel.nn_cast K O.toCone 2)
  have eB := le_mul_nn K O.toCone e _ _ he hB
  have i1 := le_mul_nn K O.toCone _ _ _ nk1
    (le_add' K O.toCone _ _ _ _ (le_add' K O.toCone _ _ _ _ eB (le_refl' K O.toCone D1)) (le_mul_nn K O.toCone _ _ _ n8 hz))
  have i2 := le_mul_nn K O.toCone _ _ _ nk2
    (le_add' K O.toCone _ _ _ _ (le_add' K O.toCone _ _ _ _ eB (le_refl' K O.toCone D2))
      (le_mul_nn K O.toCone _ _ _ (RatModel.nn_cast K O.toCone 2) (le_add' K O.toCone _ _ _ _ eB (le_refl' K O.toCone D3))))
  exact le_mul_nn K O.toCone _ _ _ (O.nn_sq ι) (le_add' K O.toCone _ _ _ _ i1 i2)

include mul_inv h10 in
/-- **h2_local_uniform with the force bounded by the full nonlinearity of a smaller field u.** -/
theorem h2_force (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (Mm : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ Mm + 2)
    (ι h ν : R) (hh : O.nn h) (hν : O.nn ν) (a u N : Nat → I → V3 R)
    (hN : ∀ t, Le K O.toCone (lsum K (fun r => K.mul (wt K kz r) (dot3 K (N t r) (N t r))) l)
      (lsum K (fun r => K.mul (wt K kz r) (dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (u t) (u t) r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (u t) (u t) r))) l))
    (hZu : ∀ t, Le K O.toCone (Zs K kz l (u t)) (Zs K kz l (a t)))
    (hBu : ∀ t, Le K O.toCone (Bs K kz l (u t)) (Bs K kz l (a t)))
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
  have nZ : O.nn (Zs K kz l (u s)) :=
    lsum_nn K O.toCone _ (fun q => O.nn_mul _ _ (dot3_nn K O.toCone _) (dot3_nn K O.toCone _)) l
  have hZs := le_trans' K O.toCone _ _ _ (hZu s) (hZ s hsn)
  have n16 := RatModel.nn_cast K O.toCone 16
  have q5m := q5_mono K O _ _ nZ hZb hZs
  have H1' := le_trans' K O.toCone _ _ _ (le_mul_nn K O.toCone (c3 K (castN K 16)) _ _ (O.nn_mul _ _ (O.nn_sq _) n16) q5m) H1
  have H2' := le_trans' K O.toCone _ _ _ (le_mul_nn K O.toCone _ _ _ n16 q5m) H2
  have H3' := le_trans' K O.toCone _ _ _ (cube_mono K O _ _ nZ hZb hZs) H3
  have F := force_absorb K O inv mul_inv h10 l kz hd h1 ι (u s) Mm hM e D1 e D2 e D3 he hD1 he hD2 he hD3 H1' H2' H3'
  have st := enst_stepV K O.toCone l h ν hh hν (wt K kz) (wt K kz) hw hw (a (s + 1)) (a s) (N s) (hs s)
  have z2 := EnstLocal.sq_mono K O _ _ nZ hZb hZs
  have G := rhs_mono K O ι e D1 D2 D3 _ _ _ _ he (hBu s) z2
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

include mul_inv h10 in
/-- **The H² level of the truncated run, uniform in the cutoff.** -/
theorem h2_filter (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (Mm : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ Mm + 2)
    (ι h ν : R) (hh : O.nn h) (hν : O.nn ν) (inN : I → Bool) (b : Nat → I → V3 R)
    (hs : ∀ t r, Step K h ν (wt K kz r) (b (t + 1) r) (b t r)
      (Nl K (l.filter inN) (TriadSparse.delta K kz) ι (kv K kz) (b t) (b t) r))
    (Zb e D1 D2 D3 : R) (hZb : O.nn Zb) (he : O.nn e) (hD1 : O.nn D1) (hD2 : O.nn D2) (hD3 : O.nn D3)
    (H1 : Le K O.toCone (K.mul (c3 K (castN K 16)) (q5 K Zb)) (K.mul (c3 K (castN K 9)) (K.mul (four K) (K.mul (c3 K e) D1))))
    (H2 : Le K O.toCone (K.mul (castN K 16) (q5 K Zb)) (K.mul (castN K 9) (K.mul (four K) (K.mul (c3 K e) D2))))
    (H3 : Le K O.toCone (c3 K Zb) (K.mul (four K) (K.mul e D3)))
    (hε : Le K O.toCone (K.mul (K.mul ι ι) (K.add (K.mul (k1 K (castN K 3) (castN K 9) (castN K 108)) e)
      (K.mul (k2 K (castN K 9) (castN K 108)) (K.add e (K.mul (castN K 2) e))))) (K.mul ν ν))
    (n : Nat) (hZ : ∀ s, s < n → Le K O.toCone (Zs K kz l (b s)) Zb) :
    Le K O.toCone (H2Linear.En K ν h (K.mul (K.mul ι ι) (K.add (K.mul (k1 K (castN K 3) (castN K 9) (castN K 108)) e)
        (K.mul (k2 K (castN K 9) (castN K 108)) (K.add e (K.mul (castN K 2) e))))) (fun s => As K kz l (b s)) (fun s => Bs K kz l (b s)) n)
      (K.add (H2Linear.En K ν h (K.mul (K.mul ι ι) (K.add (K.mul (k1 K (castN K 3) (castN K 9) (castN K 108)) e)
        (K.mul (k2 K (castN K 9) (castN K 108)) (K.add e (K.mul (castN K 2) e))))) (fun s => As K kz l (b s)) (fun s => Bs K kz l (b s)) 0)
        (K.mul (castN K n) (K.mul h (K.mul (K.mul ι ι)
          (K.add (K.mul (k1 K (castN K 3) (castN K 9) (castN K 108)) (K.add D1 (K.mul (c3 K (castN K 2)) (K.mul Zb Zb))))
            (K.mul (k2 K (castN K 9) (castN K 108)) (K.add D2 (K.mul (castN K 2) D3)))))))) := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have hN : ∀ t, Le K O.toCone
      (lsum K (fun r => K.mul (wt K kz r) (dot3 K (Nl K (l.filter inN) (TriadSparse.delta K kz) ι (kv K kz) (b t) (b t) r)
        (Nl K (l.filter inN) (TriadSparse.delta K kz) ι (kv K kz) (b t) (b t) r))) l)
      (lsum K (fun r => K.mul (wt K kz r) (dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (restr K inN (b t)) (restr K inN (b t)) r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (restr K inN (b t)) (restr K inN (b t)) r))) l) := by
    intro t
    rw [lsum_ext K _ _ (fun r => by rw [restr_eq K l inN _ ι _ (b t) (b t) r]) l]
    exact le_refl' K O.toCone _
  have hZu : ∀ t, Le K O.toCone (Zs K kz l (restr K inN (b t))) (Zs K kz l (b t)) := fun t =>
    lsum_le K O.toCone _ _ (fun p => TruncBound.part_leW K O (wt K kz p) (hw p) (b t) p (inN p)) l
  have hBu : ∀ t, Le K O.toCone (Bs K kz l (restr K inN (b t))) (Bs K kz l (b t)) := fun t =>
    lsum_le K O.toCone _ _ (fun p => TruncBound.part_leW K O _
      (O.nn_mul _ _ (O.nn_mul _ _ (hw p) (hw p)) (hw p)) (b t) p (inN p)) l
  exact h2_force K O inv mul_inv h10 l kz hd h1 Mm hM ι h ν hh hν b (fun t => restr K inN (b t))
    (fun t r => Nl K (l.filter inN) (TriadSparse.delta K kz) ι (kv K kz) (b t) (b t) r) hN hZu hBu hs
    Zb e D1 D2 D3 hZb he hD1 hD2 hD3 H1 H2 H3 hε n hZ

end Gen

end H2Filter

#print axioms H2Filter.rhs_mono
#print axioms H2Filter.h2_force
#print axioms H2Filter.h2_filter
