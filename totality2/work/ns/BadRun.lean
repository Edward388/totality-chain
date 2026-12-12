/-
  ns/BadRun.lean — T37 (goal G859c2-s2): a run of consecutive steps with large enstrophy is short, uniformly in the
  truncation — the discrete form of "the singular times of a Leray solution have finite measure".
    sum_mono       nonnegative terms: Σ_{s<m} Y_s ≤ Σ_{s<m+k} Y_s
    run_sum        c ≤ Y_{s+t} for t < L, all Y ≥ 0  ⇒  L·c ≤ Σ_{t < s+L} Y_t
    leray_run      under the cfl_global hypotheses, if Z_{t+1} ≥ b for s ≤ t < s + L (s + L ≤ n + 1), then
                   L·(hν·b) ≤ E_0 + hν·Z_0.
  Lean 4 core plus ns/BadCount.
-/
import ns.BadCount

namespace BadRun
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGalerkin CFLStep CFLGlobal EventSmall BadCount

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

theorem sum_mono (P : Cone K) (Y : Nat → R) (hY : ∀ s, P.nn (Y s)) (m : Nat) :
    ∀ k, Le K P (sumN K Y m) (sumN K Y (m + k))
  | 0 => le_refl' K P _
  | k + 1 => by
    have ih := sum_mono P Y hY m k
    show Le K P (sumN K Y m) (K.add (sumN K Y (m + k)) (Y (m + k)))
    exact le_trans' K P _ _ _ ih ⟨Y (m + k), hY (m + k), rfl⟩

theorem run_sum (P : Cone K) (Y : Nat → R) (c : R) (hY : ∀ s, P.nn (Y s)) (s : Nat) :
    ∀ L, (∀ t, t < L → Le K P c (Y (s + t))) → Le K P (K.mul (castN K L) c) (sumN K Y (s + L))
  | 0, _ => by
    refine le_trans' K P _ _ _ (le_of_eq'' K P _ K.zero ?_) ⟨_, sumN_nn K P Y hY s, K.zero_add _⟩
    show K.mul K.zero c = K.zero
    lib_ring
  | L + 1, h => by
    have ih := run_sum P Y c hY s L (fun t ht => h t (Nat.lt_succ_of_lt ht))
    have s2 := le_add' K P _ _ _ _ ih (h L (Nat.lt_succ_self L))
    show Le K P (K.mul (K.add K.one (castN K L)) c) (K.add (sumN K Y (s + L)) (Y (s + L)))
    refine le_trans' K P _ _ _ (le_of_eq'' K P _ _ ?_) s2
    lib_ring

theorem le_split {a b : Nat} (h : a ≤ b) : ∃ k, b = a + k := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, by rw [hk]; rfl⟩

include mul_inv h10 in
/-- **A run of steps with enstrophy ≥ b has length L with L·hν·b ≤ E_0 + hνZ_0.** -/
theorem leray_run (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1)
    (ι h ν Es : R) (hh : O.nn h) (hν : O.nn ν) (hEs : O.nn Es) (a N : Nat → I → V3 R)
    (hs : ∀ t r, Step K h ν (wt K kz r) (a (t + 1) r) (a t r) (N t r))
    (hneut : ∀ t, lsum K (fun r => dot3 K (N t r) (a t r)) l = K.zero)
    (hP : ∀ t, Le K O.toCone (lsum K (fun r => dot3 K (N t r) (N t r)) l)
      (lsum K (fun r => dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)) l))
    (hcfl : Le K O.toCone (beta K M ι h ν Es) (K.mul h ν))
    (h0 : Le K O.toCone (K.add (lsum K (fun r => dot3 K (a 0 r) (a 0 r)) l)
      (K.mul (beta K M ι h ν Es) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a 0 r) (a 0 r))) l))) Es) (n : Nat)
    (b : R) (s L : Nat) (hsL : s + L ≤ n + 1)
    (hrun : ∀ t, t < L →
      Le K O.toCone b (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a (s + t + 1) r) (a (s + t + 1) r))) l)) :
    Le K O.toCone (K.mul (castN K L) (K.mul (K.mul h ν) b))
      (K.add (lsum K (fun r => dot3 K (a 0 r) (a 0 r)) l)
        (K.mul (K.mul h ν) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a 0 r) (a 0 r))) l))) := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have hY : ∀ t, O.nn (K.mul (K.mul h ν) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a (t + 1) r) (a (t + 1) r))) l)) :=
    fun t => O.nn_mul _ _ (O.nn_mul _ _ hh hν) (lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (hw r) (dot3_nn K O.toCone _)) l)
  have r1 := run_sum K O.toCone _ (K.mul (K.mul h ν) b) hY s L
    (fun t ht => le_mul_nn K O.toCone _ _ _ (O.nn_mul _ _ hh hν) (hrun t ht))
  obtain ⟨k, hk⟩ := le_split hsL
  have r2 := sum_mono K O.toCone _ hY (s + L) k
  rw [← hk] at r2
  exact le_trans' K O.toCone _ _ _ r1 (le_trans' K O.toCone _ _ _ r2
    (diss_total K O inv mul_inv h10 l kz hd h1 M hM ι h ν Es hh hν hEs a N hs hneut hP hcfl h0 n))

end Gen

end BadRun

#print axioms BadRun.sum_mono
#print axioms BadRun.run_sum
#print axioms BadRun.le_split
#print axioms BadRun.leray_run
