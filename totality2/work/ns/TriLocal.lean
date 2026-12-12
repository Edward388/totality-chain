/-
  ns/TriLocal.lean — T37 (goal G859c2-s3m, pieces b and c): a local-time enstrophy bound for the explicit Galerkin
  scheme, uniform in the truncation, over an ordered field.
    tri_z:   m′·ν·Z_n + (h+h)·ν⁴·Σ_{t<n} A_{t+1} ≤ m′·ν·Z_0 + (h+h)·ν⁴·A_0 + (h+h)·C·Σ_{t<n} Z_t³,
             m′ = (ν²+ν²)(1+1), C = (ι²·5·216)²·4 (AsumMixedZ.asum_mixed_z with the steps of TriStep and TriClose.hmix);
    boot:    if c·Z_n ≤ E + K₃·Σ_{t<n} Z_t³ for every n, c ≠ 0, c ≥ 0, and E + K₃·N·Zb³ ≤ c·Zb, then Z_t ≤ Zb for t ≤ N;
    tri_local: Z_t ≤ Zb for t ≤ N when m′νZ_0 + (h+h)ν⁴A_0 + (h+h)C·N·Zb³ ≤ m′ν·Zb and m′ν ≠ 0.
    sum_le0, lt_succ_cases, one_step, boot, tri_z, tri_local
  Lean 4 core plus ns/AsumMixedZ, ns/TriClose, ns/TriWindow, ns/EnstGlobal, ns/VarChainS.
-/
import ns.AsumMixedZ
import ns.TriClose
import ns.TriWindow
import ns.EnstGlobal
import ns.VarChainS

namespace TriLocal
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ModeCount CubeCount
  ForceUniform NormCompare EnstGalerkin LatticeSum AsumCubic EnstStep EnstGlobal BadCount

section Ring
variable {R : Type} (K : CRing R) (O : OrdR K)

theorem sum_le0 (Y : Nat → R) (c : R) :
    ∀ n, (∀ t, t < n → Le K O.toCone (Y t) c) → Le K O.toCone (sumN K Y n) (K.mul (castN K n) c)
  | 0, _ => ⟨K.zero, O.nn_zero, by show K.add K.zero K.zero = K.mul K.zero c; lib_ring⟩
  | n + 1, h => by
    have ih := sum_le0 Y c n (fun t ht => h t (Nat.lt_succ_of_lt ht))
    have hn := h n (Nat.lt_succ_self n)
    have s := le_add' K O.toCone _ _ _ _ ih hn
    refine le_trans' K O.toCone _ _ _ s (le_of_eq'' K O.toCone _ _ ?_)
    show K.add (K.mul (castN K n) c) c = K.mul (K.add K.one (castN K n)) c
    lib_ring

theorem lt_succ_cases : ∀ t n : Nat, t < n + 1 → t < n ∨ t = n
  | 0, 0, _ => Or.inr rfl
  | 0, n + 1, _ => Or.inl (Nat.succ_pos n)
  | t + 1, 0, h => absurd (Nat.le_of_succ_le_succ h) (Nat.not_succ_le_zero t)
  | t + 1, n + 1, h =>
    match lt_succ_cases t n (Nat.lt_of_succ_lt_succ h) with
    | Or.inl a => Or.inl (Nat.succ_lt_succ a)
    | Or.inr e => Or.inr (congrArg Nat.succ e)

theorem one_step (c E K3 Zb : R) (Z : Nat → R) (N n : Nat) (hZ : ∀ t, O.nn (Z t)) (hZb : O.nn Zb) (hK : O.nn K3)
    (hc : O.nn c) (hc0 : c ≠ K.zero)
    (hrec : Le K O.toCone (K.mul c (Z n)) (K.add E (K.mul K3 (sumN K (fun t => K.mul (Z t) (K.mul (Z t) (Z t))) n))))
    (hbud : Le K O.toCone (K.add E (K.mul K3 (K.mul (castN K N) (K.mul Zb (K.mul Zb Zb))))) (K.mul c Zb))
    (hnN : n ≤ N) (hlt : ∀ t, t < n → Le K O.toCone (Z t) Zb) : Le K O.toCone (Z n) Zb := by
  have h3 : O.nn (K.mul Zb (K.mul Zb Zb)) := O.nn_mul _ _ hZb (O.nn_mul _ _ hZb hZb)
  have s1 := sum_le0 K O (fun t => K.mul (Z t) (K.mul (Z t) (Z t))) _ n
    (fun t ht => TriWindow.cube_le K O _ _ (hZ t) hZb (hlt t ht))
  have s2 : Le K O.toCone (K.mul (castN K n) (K.mul Zb (K.mul Zb Zb))) (K.mul (castN K N) (K.mul Zb (K.mul Zb Zb))) :=
    TriadBound.le_mul_both K O.toCone _ _ _ _ (NS3DScheme.castN_nn K O n) h3 (VarChainS.castN_le K O n N hnN)
      (le_refl' K O.toCone _)
  have s3 := le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone E)
    (le_mul_nn K O.toCone K3 _ _ hK (le_trans' K O.toCone _ _ _ s1 s2))
  exact EnstGlobal.le_of_mul_le K O c _ _ hc hc0
    (le_trans' K O.toCone _ _ _ hrec (le_trans' K O.toCone _ _ _ s3 hbud))

/-- **Bootstrap: Z_t ≤ Zb for every t < n ≤ N + 1.** -/
theorem boot (c E K3 Zb : R) (Z : Nat → R) (N : Nat) (hZ : ∀ t, O.nn (Z t)) (hZb : O.nn Zb) (hK : O.nn K3)
    (hc : O.nn c) (hc0 : c ≠ K.zero)
    (hrec : ∀ n, Le K O.toCone (K.mul c (Z n))
      (K.add E (K.mul K3 (sumN K (fun t => K.mul (Z t) (K.mul (Z t) (Z t))) n))))
    (hbud : Le K O.toCone (K.add E (K.mul K3 (K.mul (castN K N) (K.mul Zb (K.mul Zb Zb))))) (K.mul c Zb)) :
    ∀ n, n ≤ N + 1 → ∀ t, t < n → Le K O.toCone (Z t) Zb
  | 0, _, t, ht => absurd ht (Nat.not_lt_zero t)
  | n + 1, hn, t, ht => by
    have ih := boot c E K3 Zb Z N hZ hZb hK hc hc0 hrec hbud n (Nat.le_of_succ_le hn)
    cases lt_succ_cases t n ht with
    | inl a => exact ih t a
    | inr e =>
      rw [e]
      exact one_step K O c E K3 Zb Z N n hZ hZb hK hc hc0 (hrec n) hbud (Nat.le_of_succ_le_succ hn) ih

end Ring

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
/-- **m′νZ_n + (h+h)ν⁴ΣA_{t+1} ≤ m′νZ_0 + (h+h)ν⁴A_0 + (h+h)CΣZ_t³.** -/
theorem tri_z (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (ι : R) (u : Nat → I → V3 R) (M : Nat) (hM1 : 1 ≤ M)
    (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (h ν : R) (hh : O.nn h) (hν : O.nn ν)
    (hs : ∀ t r, Step K h ν (wt K kz r) (u (t + 1) r) (u t r)
      (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (u t) (u t) r)) (n : Nat) :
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
        (TriSum.Sf K l (wt K kz) u (fun s => Nl K l (TriadSparse.delta K kz) ι (kv K kz) (u s) (u s)) t)))) := by
    intro t
    have t1 : Le K O.toCone (Q K ν (K.add h h) (TriSum.Zf K l (wt K kz) u) (TriSum.Af K l (wt K kz) u) (t + 1))
        (K.add (K.mul ν (TriSum.Zf K l (wt K kz) u t)) (K.mul (K.mul (K.add h h) ν)
          (TriSum.Sf K l (wt K kz) u (fun s => Nl K l (TriadSparse.delta K kz) ι (kv K kz) (u s) (u s)) t))) :=
      TriStep.tri_step K O.toCone l h ν hν (wt K kz) hw (u (t + 1)) (u t)
      (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (u t) (u t)) (hs t)
    exact le_trans' K O.toCone _ _ _ t1 (le_of_eq3 K O _ _ (by lib_ring))
  have hmx : ∀ t, Le K O.toCone
      (K.mul (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one))
        (K.mul ν (TriSum.Sf K l (wt K kz) u (fun s => Nl K l (TriadSparse.delta K kz) ι (kv K kz) (u s) (u s)) t)))
      (K.add (K.add (K.mul (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.mul ν ν)) (TriSum.Af K l (wt K kz) u (t + 1)))
          (K.mul (K.mul (K.mul ν ν) (K.mul ν ν)) (TriSum.Af K l (wt K kz) u t)))
        (K.mul (TriClose.Cf K ι) (K.mul (TriSum.Zf K l (wt K kz) u t)
          (K.mul (TriSum.Zf K l (wt K kz) u t) (TriSum.Zf K l (wt K kz) u t))))) := fun t =>
    le_trans' K O.toCone _ _ _ (le_of_eq3 K O _ _ (by lib_ring))
      (TriClose.hmix K O inv mul_inv h10 l kz hd h1 ι u M hM1 hM ν (K.mul ν ν) (O.nn_sq ν) t)
  have hD : Le K O.toCone
      (K.add (K.mul (K.mul ν ν) (K.mul ν ν))
        (K.add (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.mul ν ν)) (K.mul (K.mul ν ν) (K.mul ν ν))))
      (K.mul (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one)) (K.mul ν ν)) :=
    le_of_eq3 K O _ _ (by lib_ring)
  exact AsumMixedZ.asum_mixed_z K O ν (K.add h h) _ _ _ (TriClose.Cf K ι) _ _ _ _
    (O.nn_add _ _ hh hh) hm hb hA step hmx hD n

include mul_inv h10 in
/-- **Local time: Z_t ≤ Zb for t ≤ N, uniform in the truncation.** -/
theorem tri_local (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (ι : R) (u : Nat → I → V3 R) (M : Nat) (hM1 : 1 ≤ M)
    (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (h ν : R) (hh : O.nn h) (hν : O.nn ν)
    (hs : ∀ t r, Step K h ν (wt K kz r) (u (t + 1) r) (u t r)
      (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (u t) (u t) r))
    (N : Nat) (Zb : R) (hZb : O.nn Zb)
    (hc0 : K.mul (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one)) ν ≠ K.zero)
    (hbud : Le K O.toCone
      (K.add (K.add (K.mul (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one))
            (K.mul ν (TriSum.Zf K l (wt K kz) u 0)))
          (K.mul (K.add h h) (K.mul (K.mul (K.mul ν ν) (K.mul ν ν)) (TriSum.Af K l (wt K kz) u 0))))
        (K.mul (K.mul (K.add h h) (TriClose.Cf K ι)) (K.mul (castN K N) (K.mul Zb (K.mul Zb Zb)))))
      (K.mul (K.mul (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one)) ν) Zb))
    (t : Nat) (ht : t ≤ N) : Le K O.toCone (TriSum.Zf K l (wt K kz) u t) Zb := by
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
    have z := tri_z K O inv mul_inv h10 l kz hd h1 ι u M hM1 hM h ν hh hν hs n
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
  exact boot K O _ _ _ Zb (TriSum.Zf K l (wt K kz) u) N hZ hZb hK hc hc0 hrec hbud (N + 1) (Nat.le_refl _) t
    (Nat.lt_succ_of_le ht)

end Gen

end TriLocal

#print axioms TriLocal.sum_le0
#print axioms TriLocal.lt_succ_cases
#print axioms TriLocal.one_step
#print axioms TriLocal.boot
#print axioms TriLocal.tri_z
#print axioms TriLocal.tri_local
