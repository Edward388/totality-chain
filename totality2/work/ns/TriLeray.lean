/-
  ns/TriLeray.lean — T37 (goal G859c2-s3o, piece b): Leray good times as restart points of the CFL local bound,
  uniform in the truncation, over an ordered field. If the enstrophy sum is bounded, c·Σ_{k<n} Z_{k+1} ≤ B for every n
  (CFLEnergy.cfl_energy), then every block of T + 1 steps after m contains a time s with c·(T+1)·Z_s ≤ B
  (good_time: the block minimum, TriRestart.min_ex / sum_ge0, and the block sum is part of the whole sum). If
  moreover B ≤ c(T+1)·Y and the CFL budget holds with Y in place of Z_s, TriCFL.cfl_at restarts there:
      c′·Y + (κ+κ)ν⁴·Y + K₃·N·Zb³ ≤ c′·Zb   ⇒   Z_{s+t} ≤ Zb for t ≤ N.
    sum_add, good_time, leray_restart
  Lean 4 core plus ns/TriCFL.
-/
import ns.TriCFL
import ns.TriRestart

namespace TriLeray
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ModeCount CubeCount
  ForceUniform NormCompare EnstGalerkin LatticeSum AsumCubic EnstStep EnstGlobal BadCount

section Ring
variable {R : Type} (K : CRing R) (O : OrdR K)

theorem sum_add (f : Nat → R) (m : Nat) :
    ∀ L, sumN K f (m + L) = K.add (sumN K f m) (sumN K (fun k => f (m + k)) L)
  | 0 => by show sumN K f m = K.add (sumN K f m) K.zero; lib_ring
  | L + 1 => by
    show K.add (sumN K f (m + L)) (f (m + L)) = K.add (sumN K f m) (K.add (sumN K (fun k => f (m + k)) L) (f (m + L)))
    rw [sum_add f m L]; lib_ring

/-- **A good time in every block: s ∈ [m+1, m+T+1] with c·(T+1)·Z_s ≤ B.** -/
theorem good_time (Z : Nat → R) (c B : R) (hZ : ∀ k, O.nn (Z k)) (hc : O.nn c)
    (hsum : ∀ n, Le K O.toCone (K.mul c (sumN K (fun k => Z (k + 1)) n)) B) (m T : Nat) :
    ∃ s, m + 1 ≤ s ∧ s ≤ m + T + 1 ∧ Le K O.toCone (K.mul c (K.mul (castN K (T + 1)) (Z s))) B := by
  obtain ⟨i, hi, hmin⟩ := TriRestart.min_ex K O (fun k => Z (m + k + 1)) T
  have hge := TriRestart.sum_ge0 K O (fun k => Z (m + k + 1)) _ (T + 1) hmin
  have hfirst : O.nn (sumN K (fun k => Z (k + 1)) m) := AsumZb.sum_nn K O _ (fun k => hZ (k + 1)) m
  have hsplit : Le K O.toCone (sumN K (fun k => Z (m + k + 1)) (T + 1)) (sumN K (fun k => Z (k + 1)) (m + (T + 1))) := by
    rw [sum_add K (fun k => Z (k + 1)) m (T + 1)]
    exact ⟨sumN K (fun k => Z (k + 1)) m, hfirst, K.add_comm _ _⟩
  have h1 := le_mul_nn K O.toCone c _ _ hc (le_trans' K O.toCone _ _ _ hge hsplit)
  refine ⟨m + i + 1, Nat.succ_le_succ (Nat.le_add_right m i), ?_, le_trans' K O.toCone _ _ _ h1 (hsum _)⟩
  exact Nat.succ_le_succ (Nat.add_le_add_left (Nat.le_of_lt_succ hi) m)

end Ring

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
/-- **Restart at a Leray good time: Z_{s+t} ≤ Zb for t ≤ N, some s ∈ [m+1, m+T+1].** -/
theorem leray_restart (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (ι : R) (u : Nat → I → V3 R) (M : Nat) (hM1 : 1 ≤ M)
    (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (h ν κ : R) (hh : O.nn h) (hν : O.nn ν)
    (hs : ∀ t r, Step K h ν (wt K kz r) (u (t + 1) r) (u t r)
      (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (u t) (u t) r))
    (hcfl : Le K O.toCone (K.mul h (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (castN K (M + 1)) (castN K (M + 1)))))
      κ) (hκ : O.nn κ)
    (c B Y : R) (hc : O.nn c)
    (hsum : ∀ n, Le K O.toCone (K.mul c (sumN K (fun k => TriSum.Zf K l (wt K kz) u (k + 1)) n)) B)
    (m T N : Nat) (Zb : R) (hZb : O.nn Zb)
    (hcT0 : K.mul c (castN K (T + 1)) ≠ K.zero)
    (hBY : Le K O.toCone B (K.mul (K.mul c (castN K (T + 1))) Y))
    (hc0 : K.mul (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one)) ν ≠ K.zero)
    (hbud : Le K O.toCone
      (K.add (K.add (K.mul (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one)) (K.mul ν Y))
          (K.mul (K.add κ κ) (K.mul (K.mul (K.mul ν ν) (K.mul ν ν)) Y)))
        (K.mul (K.mul (K.add h h) (TriClose.Cf K ι)) (K.mul (castN K N) (K.mul Zb (K.mul Zb Zb)))))
      (K.mul (K.mul (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one)) ν) Zb)) :
    ∃ s, m + 1 ≤ s ∧ s ≤ m + T + 1 ∧ ∀ t, t ≤ N → Le K O.toCone (TriSum.Zf K l (wt K kz) u (s + t)) Zb := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have hZ : ∀ s, O.nn (TriSum.Zf K l (wt K kz) u s) := fun s =>
    lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (hw r) (dot3_nn K O.toCone (u s r))) l
  obtain ⟨s, hs1, hs2, hgood⟩ := good_time K O (TriSum.Zf K l (wt K kz) u) c B hZ hc hsum m T
  -- Z_s ≤ Y by cancelling c(T+1)
  have hcT : O.nn (K.mul c (castN K (T + 1))) := O.nn_mul _ _ hc (NS3DScheme.castN_nn K O _)
  have hZY : Le K O.toCone (TriSum.Zf K l (wt K kz) u s) Y :=
    EnstGlobal.le_of_mul_le K O _ _ _ hcT hcT0
      (le_trans' K O.toCone _ _ _ (le_of_eq3 K O _ _ (by lib_ring)) (le_trans' K O.toCone _ _ _ hgood hBY))
  have hm : O.nn (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one)) :=
    O.nn_mul _ _ (O.nn_add _ _ (O.nn_sq ν) (O.nn_sq ν))
      (O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone))
  have b : Le K O.toCone
      (K.add (K.add (K.mul (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one))
            (K.mul ν (TriSum.Zf K l (wt K kz) u s)))
          (K.mul (K.add κ κ) (K.mul (K.mul (K.mul ν ν) (K.mul ν ν)) (TriSum.Zf K l (wt K kz) u s))))
        (K.mul (K.mul (K.add h h) (TriClose.Cf K ι)) (K.mul (castN K N) (K.mul Zb (K.mul Zb Zb)))))
      (K.mul (K.mul (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one)) ν) Zb) :=
    le_trans' K O.toCone _ _ _
      (le_add' K O.toCone _ _ _ _
        (le_add' K O.toCone _ _ _ _
          (le_mul_nn K O.toCone _ _ _ hm (le_mul_nn K O.toCone ν _ _ hν hZY))
          (le_mul_nn K O.toCone _ _ _ (O.nn_add _ _ hκ hκ) (le_mul_nn K O.toCone _ _ _ (O.nn_sq _) hZY)))
        (le_refl' K O.toCone _)) hbud
  exact ⟨s, hs1, hs2, fun t ht =>
    TriCFL.cfl_at K O inv mul_inv h10 l kz hd h1 ι u M hM1 hM h ν κ hh hν hs hcfl s N Zb hZb hc0 b t ht⟩

end Gen

end TriLeray

#print axioms TriLeray.sum_add
#print axioms TriLeray.good_time
#print axioms TriLeray.leray_restart
