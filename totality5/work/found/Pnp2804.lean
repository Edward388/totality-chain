/-
  T330 piece 2804. found/Pnp2804 -- W53s attack (d), step d-3: a rejected unit-zero input moves a gate.
  If two inputs give different gate counts, some gate takes different values on them (gate_diff). For the mod 2 half
  of top6_split (Pnp2800): it accepts the all-ones input, so when it rejects e_i (half_many, Pnp2802) the counts on
  1^n and on e_i differ and some gate changes value between them (half2_moves); the same holds for the mod 3 half
  (half3_moves). So the rejected unit-zero inputs of one half are covered by the sets {i : gate g moves at e_i}.
    * gate_diff, half2_moves, half3_moves.
  CIC dependence: none.
-/
import found.Pnp2803
namespace Found.Pnp2804
set_option autoImplicit false
open LibMod (md)
open Found.Pnp2579 (Gate gval)
open Found.Pnp2589 (cnt)

/-- **Different counts mean some gate moved.** -/
theorem gate_diff (n : Nat) (x y : Nat -> Bool) : forall gs : List Gate, cnt n x gs ≠ cnt n y gs ->
    Exists fun g => List.Mem g gs /\ gval n g x ≠ gval n g y
  | [], h => absurd rfl h
  | g :: gs, h => by
    cases e : (gval n g x == gval n g y) with
    | false =>
      refine ⟨g, .head _, fun he => ?_⟩
      rw [he] at e
      cases hv : gval n g y <;> (rw [hv] at e; exact nomatch e)
    | true =>
      have he : gval n g x = gval n g y := by
        cases hx : gval n g x <;> cases hy : gval n g y <;> rw [hx, hy] at e <;> first | rfl | exact nomatch e
      have h' : cnt n x gs ≠ cnt n y gs := fun hc => h (by
        show cond (gval n g x) 1 0 + cnt n x gs = cond (gval n g y) 1 0 + cnt n y gs
        rw [he, hc])
      obtain ⟨g', hm, hg⟩ := gate_diff n x y gs h'
      exact ⟨g', .tail _ hm, hg⟩

theorem cnt_ne (q c a b : Nat) (ha : Nat.beq (md q (c + a)) 0 = true) (hb : (!(Nat.beq (md q (c + b)) 0)) = true) : a ≠ b :=
  fun e => by rw [e] at ha; rw [ha] at hb; exact nomatch hb

/-- **A unit-zero input rejected by the mod 2 half moves some gate.** -/
theorem half2_moves (n c : Nat) (gs : List Gate) (h : Found.Pnp2612.Top6 n c gs) (i : Nat)
    (hr : (!(Nat.beq (md 2 (c + cnt n (Found.Pnp2802.eI i) gs)) 0)) = true) :
    Exists fun g => List.Mem g gs /\ gval n g (fun _ => true) ≠ gval n g (Found.Pnp2802.eI i) := by
  have h1 := Found.Pnp2800.top6_split n c gs h (fun _ => true)
  rw [Found.Pnp2678.andB_one n] at h1
  have ha : Nat.beq (md 2 (c + cnt n (fun _ => true) gs)) 0 = true := by
    generalize Nat.beq (md 2 (c + cnt n (fun _ => true) gs)) 0 = a at h1 ⊢
    cases a
    · exact nomatch h1
    · rfl
  exact gate_diff n _ _ gs (cnt_ne 2 c _ _ ha hr)

/-- **A unit-zero input rejected by the mod 3 half moves some gate.** -/
theorem half3_moves (n c : Nat) (gs : List Gate) (h : Found.Pnp2612.Top6 n c gs) (i : Nat)
    (hr : (!(Nat.beq (md 3 (c + cnt n (Found.Pnp2802.eI i) gs)) 0)) = true) :
    Exists fun g => List.Mem g gs /\ gval n g (fun _ => true) ≠ gval n g (Found.Pnp2802.eI i) := by
  have h1 := Found.Pnp2800.top6_split n c gs h (fun _ => true)
  rw [Found.Pnp2678.andB_one n] at h1
  have ha : Nat.beq (md 3 (c + cnt n (fun _ => true) gs)) 0 = true := by
    generalize Nat.beq (md 2 (c + cnt n (fun _ => true) gs)) 0 = a at h1
    generalize Nat.beq (md 3 (c + cnt n (fun _ => true) gs)) 0 = b at h1 ⊢
    cases a <;> cases b
    · exact nomatch h1
    · rfl
    · exact nomatch h1
    · rfl
  exact gate_diff n _ _ gs (cnt_ne 3 c _ _ ha hr)

end Found.Pnp2804

#print axioms Found.Pnp2804.gate_diff
#print axioms Found.Pnp2804.cnt_ne
#print axioms Found.Pnp2804.half2_moves
#print axioms Found.Pnp2804.half3_moves
