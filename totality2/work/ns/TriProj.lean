/-
  ns/TriProj.lean — T37 (goal G859c2-s3p): the local-time chain of ns/TriClose, ns/TriLocal for a general force N_t with
  Σ|N_t|² ≤ Σ|Nl(u_t, u_t)|² (the Leray-projected force of ns/CFLGlobal satisfies this), uniform in the truncation,
  over an ordered field — so the energy bound of CFLGlobal (same steps, same N) and the local bound apply to one run.
    hmixP, tri_zP, tri_localP
  Lean 4 core plus ns/TriLocal.
-/
import ns.TriLocal

namespace TriProj
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ModeCount CubeCount
  ForceUniform NormCompare EnstGalerkin LatticeSum AsumCubic EnstStep EnstGlobal BadCount

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
/-- **The per-step mixed bound for a force N with Σ|N_t|² ≤ Σ|Nl(u_t, u_t)|² (e.g. the Leray projection).** -/
theorem hmixP (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (ι : R) (u N : Nat → I → V3 R)
    (hP : ∀ t, Le K O.toCone (lsum K (fun r => dot3 K (N t r) (N t r)) l)
      (lsum K (fun r => dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (u t) (u t) r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (u t) (u t) r)) l)) (M : Nat) (hM1 : 1 ≤ M)
    (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (μ lam : R) (hl : O.nn lam) (t : Nat) :
    Le K O.toCone
      (K.mul (K.mul (K.add lam lam) (K.add μ μ)) (TriSum.Sf K l (wt K kz) u N t))
      (K.add (K.add (K.mul (K.mul (K.add lam lam) (K.mul μ μ)) (TriSum.Af K l (wt K kz) u (t + 1)))
          (K.mul (K.mul lam lam) (TriSum.Af K l (wt K kz) u t)))
        (K.mul (TriClose.Cf K ι) (K.mul (TriSum.Zf K l (wt K kz) u t)
          (K.mul (TriSum.Zf K l (wt K kz) u t) (TriSum.Zf K l (wt K kz) u t))))) := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have hA : ∀ s, O.nn (TriSum.Af K l (wt K kz) u s) := fun s =>
    lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (O.nn_mul _ _ (hw r) (hw r)) (dot3_nn K O.toCone (u s r))) l
  have hZ : O.nn (TriSum.Zf K l (wt K kz) u t) :=
    lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (hw r) (dot3_nn K O.toCone (u t r))) l
  have hY : O.nn (lsum K (fun r => dot3 K (N t r) (N t r)) l) := lsum_nn K O.toCone _ (fun r => dot3_nn K O.toCone _) l
  have hYl : O.nn (lsum K (fun r => dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (u t) (u t) r)
      (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (u t) (u t) r)) l) :=
    lsum_nn K O.toCone _ (fun r => dot3_nn K O.toCone _) l
  have hYb := le_trans' K O.toCone _ _ _ (TriadBound.le_mul_both K O.toCone _ _ _ _ hY hYl (hP t) (hP t))
    (ForceY.force_y K O inv mul_inv h10 l kz hd h1 ι (u t) M hM1 hM)
  exact YoungMixed.mixed_young K O _ _ _ _ _ _ μ lam (hA (t + 1)) hY (hA t) hZ (TriClose.cf_nn K O ι) hl
    (TriCS.tri_cs K O l (wt K kz) (u (t + 1)) (N t)) hYb


include mul_inv h10 in
/-- **m′νZ_n + (h+h)ν⁴ΣA_{t+1} ≤ m′νZ_0 + (h+h)ν⁴A_0 + (h+h)CΣZ_t³.** -/
theorem tri_zP (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (ι : R) (u N : Nat → I → V3 R) (M : Nat) (hM1 : 1 ≤ M)
    (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (h ν : R) (hh : O.nn h) (hν : O.nn ν)
    (hs : ∀ t r, Step K h ν (wt K kz r) (u (t + 1) r) (u t r) (N t r))
    (hP : ∀ t, Le K O.toCone (lsum K (fun r => dot3 K (N t r) (N t r)) l)
      (lsum K (fun r => dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (u t) (u t) r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (u t) (u t) r)) l)) (n : Nat) :
    Le K O.toCone
      (K.add (K.mul (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one)) (K.mul ν (TriSum.Zf K l (wt K kz) u n)))
        (K.mul (K.add h h) (K.mul (K.mul (K.mul ν ν) (K.mul ν ν))
          (sumN K (fun t => TriSum.Af K l (wt K kz) u (t + 1)) n))))
      (K.add (K.add (K.mul (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one))
            (K.mul ν (TriSum.Zf K l (wt K kz) u 0)))
          (K.mul (K.add h h) (K.mul (K.mul (K.mul ν ν) (K.mul ν ν)) (TriSum.Af K l (wt K kz) u 0))))
        (K.mul (K.add h h) (K.mul (TriClose.Cf K ι) (sumN K (fun t => K.mul (TriSum.Zf K l (wt K kz) u t)
          (K.mul (TriSum.Zf K l (wt K kz) u t) (TriSum.Zf K l (wt K kz) u t))) n)))) := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have h2 : O.nn (K.add K.one K.one) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  have hm : O.nn (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one)) :=
    O.nn_mul _ _ (O.nn_add _ _ (O.nn_sq ν) (O.nn_sq ν)) h2
  have hb : O.nn (K.mul (K.mul ν ν) (K.mul ν ν)) := O.nn_sq _
  have hA : ∀ s, O.nn (TriSum.Af K l (wt K kz) u s) := fun s =>
    lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (O.nn_mul _ _ (hw r) (hw r)) (dot3_nn K O.toCone (u s r))) l
  have step : ∀ t, Le K O.toCone (Q K ν (K.add h h) (TriSum.Zf K l (wt K kz) u) (TriSum.Af K l (wt K kz) u) (t + 1))
      (K.add (K.mul ν (TriSum.Zf K l (wt K kz) u t)) (K.mul (K.add h h) (K.mul ν
        (TriSum.Sf K l (wt K kz) u N t)))) := by
    intro t
    have t1 : Le K O.toCone (Q K ν (K.add h h) (TriSum.Zf K l (wt K kz) u) (TriSum.Af K l (wt K kz) u) (t + 1))
        (K.add (K.mul ν (TriSum.Zf K l (wt K kz) u t)) (K.mul (K.mul (K.add h h) ν)
          (TriSum.Sf K l (wt K kz) u N t))) :=
      TriStep.tri_step K O.toCone l h ν hν (wt K kz) hw (u (t + 1)) (u t)
      (N t) (hs t)
    exact le_trans' K O.toCone _ _ _ t1 (le_of_eq3 K O _ _ (by lib_ring))
  have hmx : ∀ t, Le K O.toCone
      (K.mul (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one))
        (K.mul ν (TriSum.Sf K l (wt K kz) u N t)))
      (K.add (K.add (K.mul (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.mul ν ν)) (TriSum.Af K l (wt K kz) u (t + 1)))
          (K.mul (K.mul (K.mul ν ν) (K.mul ν ν)) (TriSum.Af K l (wt K kz) u t)))
        (K.mul (TriClose.Cf K ι) (K.mul (TriSum.Zf K l (wt K kz) u t)
          (K.mul (TriSum.Zf K l (wt K kz) u t) (TriSum.Zf K l (wt K kz) u t))))) := fun t =>
    le_trans' K O.toCone _ _ _ (le_of_eq3 K O _ _ (by lib_ring))
      (hmixP K O inv mul_inv h10 l kz hd h1 ι u N hP M hM1 hM ν (K.mul ν ν) (O.nn_sq ν) t)
  have hD : Le K O.toCone
      (K.add (K.mul (K.mul ν ν) (K.mul ν ν))
        (K.add (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.mul ν ν)) (K.mul (K.mul ν ν) (K.mul ν ν))))
      (K.mul (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one)) (K.mul ν ν)) :=
    le_of_eq3 K O _ _ (by lib_ring)
  exact AsumMixedZ.asum_mixed_z K O ν (K.add h h) _ _ _ (TriClose.Cf K ι) _ _ _ _
    (O.nn_add _ _ hh hh) hm hb hA step hmx hD n

include mul_inv h10 in
/-- **Local time: Z_t ≤ Zb for t ≤ Nw, uniform in the truncation.** -/
theorem tri_localP (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (ι : R) (u N : Nat → I → V3 R) (M : Nat) (hM1 : 1 ≤ M)
    (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (h ν : R) (hh : O.nn h) (hν : O.nn ν)
    (hs : ∀ t r, Step K h ν (wt K kz r) (u (t + 1) r) (u t r) (N t r))
    (hP : ∀ t, Le K O.toCone (lsum K (fun r => dot3 K (N t r) (N t r)) l)
      (lsum K (fun r => dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (u t) (u t) r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (u t) (u t) r)) l))
    (Nw : Nat) (Zb : R) (hZb : O.nn Zb)
    (hc0 : K.mul (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one)) ν ≠ K.zero)
    (hbud : Le K O.toCone
      (K.add (K.add (K.mul (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one))
            (K.mul ν (TriSum.Zf K l (wt K kz) u 0)))
          (K.mul (K.add h h) (K.mul (K.mul (K.mul ν ν) (K.mul ν ν)) (TriSum.Af K l (wt K kz) u 0))))
        (K.mul (K.mul (K.add h h) (TriClose.Cf K ι)) (K.mul (castN K Nw) (K.mul Zb (K.mul Zb Zb)))))
      (K.mul (K.mul (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one)) ν) Zb))
    (t : Nat) (ht : t ≤ Nw) : Le K O.toCone (TriSum.Zf K l (wt K kz) u t) Zb := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have hZ : ∀ s, O.nn (TriSum.Zf K l (wt K kz) u s) := fun s =>
    lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (hw r) (dot3_nn K O.toCone (u s r))) l
  have hA : ∀ s, O.nn (TriSum.Af K l (wt K kz) u s) := fun s =>
    lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (O.nn_mul _ _ (hw r) (hw r)) (dot3_nn K O.toCone (u s r))) l
  have h2 : O.nn (K.add K.one K.one) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  have hc : O.nn (K.mul (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one)) ν) :=
    O.nn_mul _ _ (O.nn_mul _ _ (O.nn_add _ _ (O.nn_sq ν) (O.nn_sq ν)) h2) hν
  have hK : O.nn (K.mul (K.add h h) (TriClose.Cf K ι)) := O.nn_mul _ _ (O.nn_add _ _ hh hh) (TriClose.cf_nn K O ι)
  have hrec : ∀ n, Le K O.toCone
      (K.mul (K.mul (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one)) ν) (TriSum.Zf K l (wt K kz) u n))
      (K.add (K.add (K.mul (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one))
            (K.mul ν (TriSum.Zf K l (wt K kz) u 0)))
          (K.mul (K.add h h) (K.mul (K.mul (K.mul ν ν) (K.mul ν ν)) (TriSum.Af K l (wt K kz) u 0))))
        (K.mul (K.mul (K.add h h) (TriClose.Cf K ι)) (sumN K (fun t => K.mul (TriSum.Zf K l (wt K kz) u t)
          (K.mul (TriSum.Zf K l (wt K kz) u t) (TriSum.Zf K l (wt K kz) u t))) n))) := by
    intro n
    have z := tri_zP K O inv mul_inv h10 l kz hd h1 ι u N M hM1 hM h ν hh hν hs hP n
    have hS : O.nn (K.mul (K.add h h) (K.mul (K.mul (K.mul ν ν) (K.mul ν ν))
        (sumN K (fun t => TriSum.Af K l (wt K kz) u (t + 1)) n))) :=
      O.nn_mul _ _ (O.nn_add _ _ hh hh) (O.nn_mul _ _ (O.nn_sq _) (AsumZb.sum_nn K O _ (fun s => hA (s + 1)) n))
    have d : Le K O.toCone
        (K.mul (K.mul (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one)) ν) (TriSum.Zf K l (wt K kz) u n))
        (K.add (K.mul (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one)) (K.mul ν (TriSum.Zf K l (wt K kz) u n)))
          (K.mul (K.add h h) (K.mul (K.mul (K.mul ν ν) (K.mul ν ν))
            (sumN K (fun t => TriSum.Af K l (wt K kz) u (t + 1)) n)))) :=
      ⟨_, hS, by lib_ring⟩
    exact le_trans' K O.toCone _ _ _ d (le_trans' K O.toCone _ _ _ z (le_of_eq3 K O _ _ (by lib_ring)))
  exact TriLocal.boot K O _ _ _ Zb (TriSum.Zf K l (wt K kz) u) Nw hZ hZb hK hc hc0 hrec hbud (Nw + 1) (Nat.le_refl _) t
    (Nat.lt_succ_of_le ht)

end Gen

end TriProj

#print axioms TriProj.hmixP
#print axioms TriProj.tri_zP
#print axioms TriProj.tri_localP
