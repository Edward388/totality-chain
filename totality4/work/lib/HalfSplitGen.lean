/-
  lib/HalfSplitGen.lean — T46 shared library, cycle 306 (G1): splitting off m/2 from a balanced list (general m).

  Version of bal from agent2 hodge/Indecomp (2 Σ (t a % m) = |A| m for every unit t) with only the unit list replaced by LibEulerPhi.units (fgcd):
    tsumL m t A      Σ_{a ∈ A} (t a) % m        (core %, same definition as agent2 tsum)
    balL m A         (units m).all (fun t => 2·tsumL = |A|·m)
    all_iff_mem      List.all p l = true ↔ ∀ x ∈ l, p x = true   (each direction separately; core List.all_eq_true uses propext)
    unit_odd         t ∈ units (2k) ⇒ t odd
    half_split       0 < k:  balL (2k) (k :: rest) ⇒ balL (2k) rest
  (Axiom-free version of agent2 open/OPEN_LEMMAS_HODGE.half_split_general: fgcd units instead of Nat.gcd units — the same list, so linked by rfl for each m.)
  Lean 4 core only, no axioms.
-/
import lib.NatModBridge
import lib.EulerPhi
import lib.PhiFact

namespace LibHalfSplit
open LibMod LibNatMod LibEulerPhi LibFastGcd LibDist

def tsumL (m t : Nat) : List Nat → Nat
  | [] => 0
  | a :: l => (t * a) % m + tsumL m t l

def balL (m : Nat) (A : List Nat) : Bool :=
  (units m).all (fun t => Nat.beq (tsumL m t A + tsumL m t A) (A.length * m))

theorem all_mem {p : Nat → Bool} : ∀ {l : List Nat}, l.all p = true → ∀ x, x ∈ l → p x = true
  | [], _, _, h => nomatch h
  | a :: l, h, x, hx => by
    have h' : (p a && l.all p) = true := h
    cases hp : p a with
    | false => rw [hp] at h'; exact Bool.noConfusion h'
    | true =>
      rw [hp] at h'
      cases hx with
      | head => exact hp
      | tail _ hx' => exact all_mem h' x hx'

theorem all_of_mem {p : Nat → Bool} : ∀ {l : List Nat}, (∀ x, x ∈ l → p x = true) → l.all p = true
  | [], _ => rfl
  | a :: l, h => by
    show (p a && l.all p) = true
    rw [h a (.head _), all_of_mem (fun x hx => h x (.tail _ hx))]; rfl

theorem unit_odd {k t : Nat} (ht : t ∈ units (2 * k)) : ∃ s, t = 2 * s + 1 := by
  have hu := (mem_filt ht).2
  have hg : fgcd t (2 * k) = 1 := beq_true hu
  have h2 : md 2 t < 2 := md_lt (by decide) t
  cases e : md 2 t with
  | zero =>
    exfalso
    have h2t : 2 ∣ t := dvd_of_md_zero e
    have := dvd_fgcd h2t ⟨k, rfl⟩
    rw [hg] at this
    have := LibGcd.dvd_one' this
    exact absurd this (by decide)
  | succ r =>
    have hr : r = 0 := by
      rw [e] at h2; exact Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ h2)) (Nat.zero_le r)
    have := spec 2 t
    rw [e, hr] at this
    exact ⟨dv 2 t, this⟩

/-- **Splitting off m/2.** -/
theorem half_split {k : Nat} (hk : 0 < k) (rest : List Nat) (h : balL (2 * k) (k :: rest) = true) :
    balL (2 * k) rest = true := by
  apply all_of_mem
  intro t ht
  have h1 := beq_true (all_mem h t ht)
  obtain ⟨s, hs⟩ := unit_odd ht
  have hk' : (t * k) % (2 * k) = k := by rw [hs]; exact half_mul_odd hk s
  have e1 : tsumL (2 * k) t (k :: rest) = k + tsumL (2 * k) t rest := by
    show (t * k) % (2 * k) + tsumL (2 * k) t rest = _; rw [hk']
  rw [e1, show (k :: rest).length = rest.length + 1 from rfl] at h1
  -- 2k + 2T = (|rest| + 1)·2k ⇒ 2T = |rest|·2k
  have h2 : (tsumL (2 * k) t rest + tsumL (2 * k) t rest) + 2 * k = rest.length * (2 * k) + 2 * k := by
    rw [show rest.length * (2 * k) + 2 * k = (rest.length + 1) * (2 * k) by lib_nat, ← h1]; lib_nat
  have h3 := LibPhiFact.add_cancel _ _ _ h2
  show Nat.beq _ _ = true
  rw [h3]; exact beq_self _

end LibHalfSplit

#print axioms LibHalfSplit.all_mem
#print axioms LibHalfSplit.unit_odd
#print axioms LibHalfSplit.half_split

#print axioms LibHalfSplit.all_of_mem
