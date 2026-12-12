/-
  ns/Kuhn11.lean — T37 goal NS-CN1c-2 (door parity): for a labelling ℓ of the grid points, the doors (valid
  configurations whose facet carries each label k < n once) form a duplicate-free list closed under the
  facet-neighbour involution nb (ns/Kuhn3, Kuhn6, Kuhn7, Kuhn9) and under the switch inside the simplex sw
  (ns/Kuhn7). By ns/InvPar.parity2 the numbers of doors fixed by nb (doors on the boundary of the box) and fixed by
  sw (doors of simplices without a second door, i.e. fully labelled ones) have the same parity.
    doorB, doorB_iff, isDoor_of    Boolean door test
    doors, mem_doors, doors_mem    the door list
    nb_doors, sw_doors, nb_inv, sw_inv
    door_parity
  Lean 4 core plus ns/Kuhn7, ns/Kuhn10. Proofs by hand.
-/
import ns.Kuhn7
import ns.Kuhn10

namespace Kuhn11
open Kuhn3 Kuhn4 Kuhn5 Kuhn6 Kuhn7 Kuhn8 Kuhn9 Kuhn10 InvPar

/-- The Boolean door test. -/
def doorB (n : Nat) (ℓ : List Nat → Nat) (x : Cfg) : Bool :=
  allBelow (fun k => Nat.beq (cnt k (eraseN (labsOf ℓ x) x.2.2)) 1) n

theorem isDoor_of (n : Nat) (ℓ : List Nat → Nat) (x : Cfg) (h : doorB n ℓ x = true) : isDoor n ℓ x :=
  fun k hk => eq_of_beq _ _ (allBelow_of _ n h k hk)

theorem doorB_of (n : Nat) (ℓ : List Nat → Nat) (x : Cfg) (h : isDoor n ℓ x) : doorB n ℓ x = true :=
  of_allBelow _ n (fun k hk => (congrArg (fun m => Nat.beq m 1) (h k hk)).trans (beq_self 1))

/-- The doors of the Kuhn triangulation of {0, …, M}ⁿ. -/
def doors (M n : Nat) (ℓ : List Nat → Nat) : List Cfg := filterL (doorB n ℓ) (cfgs M n)

theorem mem_doors (M n : Nat) (hM : 0 < M) (ℓ : List Nat → Nat) (x : Cfg) (h : x ∈ doors M n ℓ) :
    Valid M n x ∧ isDoor n ℓ x :=
  have r := mem_filter (doorB n ℓ) h
  ⟨mem_cfgs M n hM x r.1, isDoor_of n ℓ x r.2⟩

theorem doors_mem (M n : Nat) (ℓ : List Nat → Nat) (b ps : List Nat) (i : Nat) (hv : Valid M n (b, ps, i))
    (hd : isDoor n ℓ (b, ps, i)) : (b, ps, i) ∈ doors M n ℓ :=
  filter_mem (doorB n ℓ) (doorB_of n ℓ _ hd) (cfgs_mem M n b ps i hv)

theorem doors_mem' (M n : Nat) (ℓ : List Nat → Nat) (y : Cfg) (hv : Valid M n y) (hd : isDoor n ℓ y) :
    y ∈ doors M n ℓ :=
  filter_mem (doorB n ℓ) (doorB_of n ℓ y hd) (cfgs_mem M n y.1 y.2.1 y.2.2 hv)

theorem i_le (M n : Nat) (b ps : List Nat) (i : Nat) (hv : Valid M n (b, ps, i)) : i ≤ ps.length := by
  have e : ps.length = n := hv.2.2.2.1
  rw [e]
  exact hv.2.2.2.2

theorem nb_doors (M n : Nat) (hM : 0 < M) (ℓ : List Nat → Nat) (x : Cfg) (h : x ∈ doors M n ℓ) :
    nb M x ∈ doors M n ℓ := by
  have r := mem_doors M n hM ℓ x h
  match x, r with
  | (b, ps, i), ⟨hv, hd⟩ =>
    have hv' := nb_valid M n b ps i hv
    have hd' := door_nb n M ℓ b ps i (i_le M n b ps i hv) hd
    exact doors_mem' M n ℓ _ hv' hd'

theorem sw_doors (M n : Nat) (hM : 0 < M) (ℓ : List Nat → Nat) (x : Cfg) (h : x ∈ doors M n ℓ) :
    sw ℓ x ∈ doors M n ℓ := by
  have r := mem_doors M n hM ℓ x h
  match x, r with
  | (b, ps, i), ⟨hv, hd⟩ =>
    have hi := i_le M n b ps i hv
    have hd' := door_sw n ℓ b ps i hi hd
    have hle := (sw_sw ℓ b ps i hi).2
    have hv' : Valid M n (b, ps, findOther (labsOf ℓ (b, ps, i)) i) := by
      refine ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, ?_⟩
      have e : ps.length = n := hv.2.2.2.1
      have h2 : findOther (labsOf ℓ (b, ps, i)) i ≤ ps.length := hle
      rw [e] at h2
      exact h2
    exact doors_mem' M n ℓ _ hv' hd'

theorem nb_inv (M n : Nat) (hM : 0 < M) (ℓ : List Nat → Nat) (x : Cfg) (h : x ∈ doors M n ℓ) :
    nb M (nb M x) = x := by
  have r := mem_doors M n hM ℓ x h
  match x, r with
  | (b, [], i), ⟨hv, _⟩ => exact nb_nb M b [] i hv.2.1 trivial
  | (b, p :: ps, i), ⟨hv, _⟩ => exact nb_nb M b (p :: ps) i hv.2.1 (head_in n p b ps hv.1 hv.2.2.1)

theorem sw_inv (M n : Nat) (hM : 0 < M) (ℓ : List Nat → Nat) (x : Cfg) (h : x ∈ doors M n ℓ) :
    sw ℓ (sw ℓ x) = x := by
  have r := mem_doors M n hM ℓ x h
  match x, r with
  | (b, ps, i), ⟨hv, _⟩ => exact (sw_sw ℓ b ps i (i_le M n b ps i hv)).1

/-- **Door parity**: boundary doors and doors of fully labelled simplices have the same parity. -/
theorem door_parity (dec : DecidableEq Cfg) (M n : Nat) (hM : 0 < M) (ℓ : List Nat → Nat) :
    ∃ a c, fixC dec (nb M) (doors M n ℓ) + 2 * a = fixC dec (sw ℓ) (doors M n ℓ) + 2 * c :=
  parity2 dec (nb M) (sw ℓ) (doors M n ℓ) (nd_filter _ _ (nd_cfgs M n))
    (nb_doors M n hM ℓ) (nb_inv M n hM ℓ) (sw_doors M n hM ℓ) (sw_inv M n hM ℓ)

end Kuhn11

#print axioms Kuhn11.doorB
#print axioms Kuhn11.isDoor_of
#print axioms Kuhn11.doorB_of
#print axioms Kuhn11.doors
#print axioms Kuhn11.mem_doors
#print axioms Kuhn11.doors_mem
#print axioms Kuhn11.doors_mem'
#print axioms Kuhn11.i_le
#print axioms Kuhn11.nb_doors
#print axioms Kuhn11.sw_doors
#print axioms Kuhn11.nb_inv
#print axioms Kuhn11.sw_inv
#print axioms Kuhn11.door_parity
