/-
  ns/TriRestart.lean — T37 (goal G859c2-s3n, piece a): a restart point inside the local-time window of ns/TriLocal,
  uniform in the truncation, over an ordered field. Under the TriLocal budget on [0, N] (N = T + 1),
      m′νZ_0 + (h+h)ν⁴A_0 + (h+h)C·N·Zb³ ≤ m′ν·Zb,
  there is a time s with 1 ≤ s ≤ N where both
      Z_s ≤ Zb   and   N·((h+h)ν⁴·A_s) ≤ m′ν·Zb,
  i.e. the palinstrophy is at most the window average of the A sum (min_ex, sum_ge0: N·min ≤ Σ). This is the input
  of the next window (a restart of TriLocal at s).
    min_ex, sum_ge0, restart_point
  Lean 4 core plus ns/TriLocal.
-/
import ns.TriLocal

namespace TriRestart
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ModeCount CubeCount
  ForceUniform NormCompare EnstGalerkin LatticeSum AsumCubic EnstStep EnstGlobal BadCount

section Ring
variable {R : Type} (K : CRing R) (O : OrdR K)

/-- a minimum among d_0 … d_T (totality of the order, no classical logic) -/
theorem min_ex (d : Nat → R) : ∀ T, ∃ i, i < T + 1 ∧ ∀ j, j < T + 1 → Le K O.toCone (d i) (d j)
  | 0 => ⟨0, Nat.zero_lt_succ 0, fun j hj => by
      cases TriLocal.lt_succ_cases j 0 hj with
      | inl a => exact absurd a (Nat.not_lt_zero j)
      | inr e => rw [e]; exact le_refl' K O.toCone _⟩
  | T + 1 => by
    obtain ⟨i, hi, hmin⟩ := min_ex d T
    cases O.total (d i) (d (T + 1)) with
    | inl h =>
      refine ⟨i, Nat.lt_succ_of_lt hi, fun j hj => ?_⟩
      cases TriLocal.lt_succ_cases j (T + 1) hj with
      | inl l => exact hmin j l
      | inr e => rw [e]; exact h
    | inr h =>
      refine ⟨T + 1, Nat.lt_succ_self _, fun j hj => ?_⟩
      cases TriLocal.lt_succ_cases j (T + 1) hj with
      | inl l => exact le_trans' K O.toCone _ _ _ h (hmin j l)
      | inr e => rw [e]; exact le_refl' K O.toCone _

/-- c ≤ Y_t for t < n ⇒ n·c ≤ Σ_{t<n} Y_t -/
theorem sum_ge0 (Y : Nat → R) (c : R) :
    ∀ n, (∀ t, t < n → Le K O.toCone c (Y t)) → Le K O.toCone (K.mul (castN K n) c) (sumN K Y n)
  | 0, _ => ⟨K.zero, O.nn_zero, by show K.add (K.mul K.zero c) K.zero = K.zero; lib_ring⟩
  | n + 1, h => by
    have ih := sum_ge0 Y c n (fun t ht => h t (Nat.lt_succ_of_lt ht))
    have hn := h n (Nat.lt_succ_self n)
    have s := le_add' K O.toCone _ _ _ _ ih hn
    refine le_trans' K O.toCone _ _ _ (le_of_eq'' K O.toCone _ _ ?_) s
    show K.mul (K.add K.one (castN K n)) c = K.add (K.mul (castN K n) c) c
    lib_ring

end Ring

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
/-- **A restart point s ∈ [1, T + 1]: Z_s ≤ Zb and (T+1)·(h+h)ν⁴A_s ≤ m′ν·Zb.** -/
theorem restart_point (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (ι : R) (u : Nat → I → V3 R) (M : Nat) (hM1 : 1 ≤ M)
    (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (h ν : R) (hh : O.nn h) (hν : O.nn ν)
    (hs : ∀ t r, Step K h ν (wt K kz r) (u (t + 1) r) (u t r)
      (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (u t) (u t) r))
    (T : Nat) (Zb : R) (hZb : O.nn Zb)
    (hc0 : K.mul (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one)) ν ≠ K.zero)
    (hbud : Le K O.toCone
      (K.add (K.add (K.mul (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one))
            (K.mul ν (TriSum.Zf K l (wt K kz) u 0)))
          (K.mul (K.add h h) (K.mul (K.mul (K.mul ν ν) (K.mul ν ν)) (TriSum.Af K l (wt K kz) u 0))))
        (K.mul (K.mul (K.add h h) (TriClose.Cf K ι)) (K.mul (castN K (T + 1)) (K.mul Zb (K.mul Zb Zb)))))
      (K.mul (K.mul (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one)) ν) Zb)) :
    ∃ s, 1 ≤ s ∧ s ≤ T + 1 ∧ Le K O.toCone (TriSum.Zf K l (wt K kz) u s) Zb ∧
      Le K O.toCone (K.mul (castN K (T + 1)) (K.mul (K.add h h) (K.mul (K.mul (K.mul ν ν) (K.mul ν ν))
          (TriSum.Af K l (wt K kz) u s))))
        (K.mul (K.mul (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one)) ν) Zb) := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have hZ : ∀ s, O.nn (TriSum.Zf K l (wt K kz) u s) := fun s =>
    lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (hw r) (dot3_nn K O.toCone (u s r))) l
  have hloc := TriLocal.tri_local K O inv mul_inv h10 l kz hd h1 ι u M hM1 hM h ν hh hν hs (T + 1) Zb hZb hc0 hbud
  -- the A sum over the window
  have z := TriLocal.tri_z K O inv mul_inv h10 l kz hd h1 ι u M hM1 hM h ν hh hν hs (T + 1)
  have hsum := TriLocal.sum_le0 K O (fun t => K.mul (TriSum.Zf K l (wt K kz) u t)
      (K.mul (TriSum.Zf K l (wt K kz) u t) (TriSum.Zf K l (wt K kz) u t))) _ (T + 1)
    (fun t ht => TriWindow.cube_le K O _ _ (hZ t) hZb (hloc t (Nat.le_of_lt ht)))
  have hc3 := le_mul_nn K O.toCone (K.mul (K.add h h) (TriClose.Cf K ι)) _ _
    (O.nn_mul _ _ (O.nn_add _ _ hh hh) (TriClose.cf_nn K O ι)) hsum
  have hZT : O.nn (K.mul (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one))
      (K.mul ν (TriSum.Zf K l (wt K kz) u (T + 1)))) :=
    O.nn_mul _ _ (O.nn_mul _ _ (O.nn_add _ _ (O.nn_sq ν) (O.nn_sq ν))
      (O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone))) (O.nn_mul _ _ hν (hZ _))
  -- (h+h)ν⁴·Σ_{t<T+1} A_{t+1} ≤ m′ν·Zb
  have hA : Le K O.toCone (K.mul (K.add h h) (K.mul (K.mul (K.mul ν ν) (K.mul ν ν))
        (sumN K (fun t => TriSum.Af K l (wt K kz) u (t + 1)) (T + 1))))
      (K.mul (K.mul (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one)) ν) Zb) :=
    le_trans' K O.toCone _ _ _ ⟨_, hZT, by lib_ring⟩ (le_trans' K O.toCone _ _ _ z
      (le_trans' K O.toCone _ _ _ (le_of_eq3 K O _ _ (by lib_ring))
        (le_trans' K O.toCone _ _ _ (le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone _) hc3) hbud)))
  obtain ⟨i, hi, hmin⟩ := min_ex K O (fun t => TriSum.Af K l (wt K kz) u (t + 1)) T
  have hge := sum_ge0 K O (fun t => TriSum.Af K l (wt K kz) u (t + 1)) _ (T + 1) hmin
  have hge' := le_mul_nn K O.toCone (K.add h h) _ _ (O.nn_add _ _ hh hh)
    (le_mul_nn K O.toCone (K.mul (K.mul ν ν) (K.mul ν ν)) _ _ (O.nn_sq _) hge)
  refine ⟨i + 1, Nat.succ_le_succ (Nat.zero_le i), hi, hloc (i + 1) hi, ?_⟩
  exact le_trans' K O.toCone _ _ _ (le_of_eq3 K O _ _ (by lib_ring)) (le_trans' K O.toCone _ _ _ hge' hA)

end Gen

end TriRestart

#print axioms TriRestart.min_ex
#print axioms TriRestart.sum_ge0
#print axioms TriRestart.restart_point
