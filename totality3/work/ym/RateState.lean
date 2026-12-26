/-
  ym/RateState — T45, CL1-b3, step 4b, route 3, step 3-5b1g: energies that at most halve keep a closed box closed.
  Model: a list of pairs (r, r'), r = x/l and r' = x'/l' the eigenvalues divided by the largest one at two values of β.  With r = e^(−E)
  the condition r'^2 ≤ r says E' ≥ E/2: the energy above the ground state falls at most by the factor 2.
    half_time   Σ r'^(2n) ≤ Σ r^n
    count_half  the number of states at the time 2n after the change is at most the one at the time n before
    loss_half   **a loss at most u at the time n before gives a loss at most u² at the time 2n after**
  So a change of β that at most halves the energies costs one doubling of the time side, whatever the size of the box.  The step of β
  that ym/RateDiv needs is then one for which the energies above the ground state at most halve.
  A statement about finite lists of numbers; that the lattice partition functions are such sums is not proved here.
  Lean 4 core only, no axioms.
-/
import ym.EffState

namespace RateState

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing
open LinkIntegral (pwR)
open YMChain (Pos)
open FluxSpec (tr pw_dbl pw0 tr0)

theorem pw_o : ∀ n, pwR ratR ratR.one n = ratR.one
  | 0 => rfl
  | n + 1 => by
    show ratR.mul (pwR ratR ratR.one n) ratR.one = ratR.one
    rw [pw_o n]
    lib_ring

theorem pw_sq (x : Q) : ∀ n, pwR ratR (ratR.mul x x) n = ratR.mul (pwR ratR x n) (pwR ratR x n)
  | 0 => by
    show ratR.one = ratR.mul ratR.one ratR.one
    lib_ring
  | n + 1 => by
    show ratR.mul (pwR ratR (ratR.mul x x) n) (ratR.mul x x) = ratR.mul (ratR.mul (pwR ratR x n) x) (ratR.mul (pwR ratR x n) x)
    rw [pw_sq x n]
    generalize pwR ratR x n = p
    lib_ring

/-- the condition on the pairs -/
def Half (ps : List (Q × Q)) : Prop := ∀ p, p ∈ ps → ratO.le ratR.zero p.1 ∧ ratO.le p.1 ratR.one ∧ ratO.le ratR.zero p.2 ∧ ratO.le p.2 ratR.one ∧ ratO.le (ratR.mul p.2 p.2) p.1

theorem half_time (n : Nat) : ∀ ps : List (Q × Q), Half ps → ratO.le (tr (n + n) (ps.map Prod.snd)) (tr n (ps.map Prod.fst))
  | [], _ => ratO.le_refl _
  | p :: ps, h => by
    obtain ⟨_, _, h3, _, h5⟩ := h p (List.Mem.head _)
    have a := TwistGrow.pw_up (ratR.mul p.2 p.2) p.1 (ratO.mul_nonneg _ _ h3 h3) h5 n
    rw [pw_sq, ← pw_dbl] at a
    exact ratO.add_le_add _ _ _ _ a (half_time n ps (fun q hq => h q (List.Mem.tail _ hq)))

theorem fst_in : ∀ ps : List (Q × Q), Half ps → ∀ x, x ∈ ps.map Prod.fst → ratO.le ratR.zero x ∧ ratO.le x ratR.one
  | [], _, _, hx => nomatch hx
  | p :: ps, h, x, hx => by
    cases hx with
    | head => exact ⟨(h p (List.Mem.head _)).1, (h p (List.Mem.head _)).2.1⟩
    | tail _ hx => exact fst_in ps (fun q hq => h q (List.Mem.tail _ hq)) x hx

theorem snd_in : ∀ ps : List (Q × Q), Half ps → ∀ x, x ∈ ps.map Prod.snd → ratO.le ratR.zero x ∧ ratO.le x ratR.one
  | [], _, _, hx => nomatch hx
  | p :: ps, h, x, hx => by
    cases hx with
    | head => exact ⟨(h p (List.Mem.head _)).2.2.1, (h p (List.Mem.head _)).2.2.2.1⟩
    | tail _ hx => exact snd_in ps (fun q hq => h q (List.Mem.tail _ hq)) x hx

/-- the list with the ground state -/
def L1 (ps : List (Q × Q)) : List Q := ratR.one :: ps.map Prod.fst
def L2 (ps : List (Q × Q)) : List Q := ratR.one :: ps.map Prod.snd

theorem l1_in (ps : List (Q × Q)) (h : Half ps) (x : Q) (hx : x ∈ L1 ps) : ratO.le ratR.zero x ∧ ratO.le x ratR.one := by
  cases hx with
  | head => exact ⟨one_nn, ratO.le_refl _⟩
  | tail _ hx => exact fst_in ps h x hx

theorem l2_in (ps : List (Q × Q)) (h : Half ps) (x : Q) (hx : x ∈ L2 ps) : ratO.le ratR.zero x ∧ ratO.le x ratR.one := by
  cases hx with
  | head => exact ⟨one_nn, ratO.le_refl _⟩
  | tail _ hx => exact snd_in ps h x hx

theorem count_half (n : Nat) (ps : List (Q × Q)) (h : Half ps) : ratO.le (tr (n + n) (L2 ps)) (tr n (L1 ps)) := by
  show ratO.le (ratR.add (pwR ratR ratR.one (n + n)) (tr (n + n) (ps.map Prod.snd))) (ratR.add (pwR ratR ratR.one n) (tr n (ps.map Prod.fst)))
  rw [pw_o, pw_o]
  exact ratO.add_le_add _ _ _ _ (ratO.le_refl _) (half_time n ps h)

/-- **one doubling of the time pays for the change** -/
theorem loss_half (n : Nat) (u : Q) (ps : List (Q × Q)) (h : Half ps) (hu : ratO.le ratR.zero u)
    (f : ratO.le (ratR.mul (tr n (L1 ps)) (tr n (L1 ps))) (ratR.mul u (tr (n + n) (L1 ps)))) :
    ratO.le (ratR.mul (tr (n + n) (L2 ps)) (tr (n + n) (L2 ps))) (ratR.mul (ratR.mul u u) (tr (n + n + (n + n)) (L2 ps))) := by
  have p : Pos ratR ratO (pwR ratR ratR.one n) := by
    rw [pw_o]
    exact ⟨one_nn, HaarGenS.one_ne⟩
  have a := EffState.count_low n ratR.one u (L1 ps) (fun x hx => (l1_in ps h x hx).1) (List.Mem.head _) (fun x hx => (l1_in ps h x hx).2) p hu f
  refine EffState.count_up (n + n) ratR.one u (L2 ps) (fun x hx => (l2_in ps h x hx).1) (List.Mem.head _) hu (ratO.le_trans _ _ _ (count_half n ps h) ?_)
  rw [pw_o] at a ⊢
  exact a

end RateState

#print axioms RateState.half_time
#print axioms RateState.count_half
#print axioms RateState.loss_half
