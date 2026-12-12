/-
  ns/GoodStep.lean — T37 (goal G859c2-s3a): every long enough stretch of steps contains a step with small enstrophy,
  for arbitrary data and uniformly in the truncation (the corollary of ns/BadRun used to place window starts).
    split_run      for a family Y and a bound b over an ordered ring: either Y_t ≤ b for some t < L, or b ≤ Y_t for all t < L
                   (finite case split on the total order, no choice)
    good_step      under the cfl_global hypotheses, if L·hν·b ≤ E_0 + hν·Z_0 fails and s + L ≤ n + 1, then some
                   s ≤ t < s + L has Z_{t+1} ≤ b.
  Lean 4 core plus ns/BadRun.
-/
import ns.BadRun

namespace GoodStep
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGalerkin CFLStep CFLGlobal EventSmall BadCount BadRun

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

theorem split_run (Y : Nat → R) (b : R) :
    ∀ L, (∃ t, t < L ∧ Le K O.toCone (Y t) b) ∨ (∀ t, t < L → Le K O.toCone b (Y t))
  | 0 => Or.inr (fun t ht => absurd ht (Nat.not_lt_zero t))
  | L + 1 => by
    cases split_run Y b L with
    | inl h =>
      obtain ⟨t, ht, hb⟩ := h
      exact Or.inl ⟨t, Nat.lt_succ_of_lt ht, hb⟩
    | inr h =>
      cases O.total (Y L) b with
      | inl hb => exact Or.inl ⟨L, Nat.lt_succ_self L, hb⟩
      | inr hb =>
        refine Or.inr (fun t ht => ?_)
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ht) with
        | inl h' => exact h t h'
        | inr h' => rw [h']; exact hb

include mul_inv h10 in
/-- **A long stretch contains a good step.** -/
theorem good_step (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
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
    (hL : ¬ Le K O.toCone (K.mul (castN K L) (K.mul (K.mul h ν) b))
      (K.add (lsum K (fun r => dot3 K (a 0 r) (a 0 r)) l)
        (K.mul (K.mul h ν) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a 0 r) (a 0 r))) l)))) :
    ∃ t, t < L ∧
      Le K O.toCone (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a (s + t + 1) r) (a (s + t + 1) r))) l) b := by
  cases split_run K O (fun t => lsum K (fun r => K.mul (wt K kz r) (dot3 K (a (s + t + 1) r) (a (s + t + 1) r))) l) b L with
  | inl h' => exact h'
  | inr h' =>
    exact absurd (leray_run K O inv mul_inv h10 l kz hd h1 M hM ι h ν Es hh hν hEs a N hs hneut hP hcfl h0 n b s L hsL h') hL

end Gen

end GoodStep

#print axioms GoodStep.split_run
#print axioms GoodStep.good_step
