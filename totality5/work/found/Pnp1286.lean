/-
  T330 piece 1286. found/Pnp1286 -- certificates for last touchers (route (a)-2, step (viii), part
  (b), PNP_MAP note 91 progress 36: the evidence lists a claimed last toucher as a flag and a block u,
  and one universal check per block w' confirms it. lastB p n = some u exactly when u < n, p u holds
  and no block between u and n has p (last_some), lastB p n = none exactly when no block below n has
  p (last_none); so the claim (fl, u) is right exactly when the check LCk passes at every w'
  (lck_iff)).

  LCk, clm; last_none, last_some, lck_iff.
    * LCk; last_none, last_some, lck_iff.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp692

namespace Found.Pnp1286

open Found.Pnp692 (lastB)

/-- The universal check of the claim (fl, u) at block w'. -/
def LCk (p : Nat -> Bool) (n : Nat) (fl : Bool) (u w' : Nat) : Prop :=
  match fl with
  | true => u < n /\ p u = true /\ (u < w' -> w' < n -> p w' = false)
  | false => w' < n -> p w' = false

def clm (fl : Bool) (u : Nat) : Option Nat :=
  match fl with
  | true => some u
  | false => none

theorem last_none (p : Nat -> Bool) : forall n, lastB p n = none <-> forall w, w < n -> p w = false
  | 0 => Iff.intro (fun _ w h => absurd h (Nat.not_lt_zero w)) (fun _ => rfl)
  | n + 1 => by
    show (match p n with | true => some n | false => lastB p n) = none <-> _
    cases hp : p n with
    | true =>
      refine Iff.intro (fun h => by cases h) (fun h => ?_)
      rw [h n (Nat.lt_succ_self n)] at hp
      exact Bool.noConfusion hp
    | false =>
      refine Iff.intro (fun h w hw => ?_) (fun h => (last_none p n).mpr (fun w hw => h w (Nat.lt_succ_of_lt hw)))
      cases Nat.lt_or_ge w n with
      | inl hl => exact (last_none p n).mp h w hl
      | inr hg =>
        have e : w = n := Nat.le_antisymm (Nat.le_of_lt_succ hw) hg
        rw [e]; exact hp

theorem last_some (p : Nat -> Bool) : forall n u, lastB p n = some u <->
    (u < n /\ p u = true /\ forall w, u < w -> w < n -> p w = false)
  | 0, u => Iff.intro (fun h => by cases h) (fun h => absurd h.1 (Nat.not_lt_zero u))
  | n + 1, u => by
    show (match p n with | true => some n | false => lastB p n) = some u <-> _
    cases hp : p n with
    | true =>
      refine Iff.intro (fun h => ?_) (fun h => ?_)
      · have e : n = u := Option.some.inj h
        rw [<- e]
        exact ⟨Nat.lt_succ_self n, hp, fun w h1 h2 => absurd (Nat.lt_of_lt_of_le h1 (Nat.le_of_lt_succ h2)) (Nat.lt_irrefl n)⟩
      · cases Nat.lt_or_ge u n with
        | inl hl =>
          have q := h.2.2 n hl (Nat.lt_succ_self n)
          rw [hp] at q; exact Bool.noConfusion q
        | inr hg =>
          have e : u = n := Nat.le_antisymm (Nat.le_of_lt_succ h.1) hg
          rw [e]
    | false =>
      refine Iff.intro (fun h => ?_) (fun h => ?_)
      · have q := (last_some p n u).mp h
        refine ⟨Nat.lt_succ_of_lt q.1, q.2.1, fun w h1 h2 => ?_⟩
        cases Nat.lt_or_ge w n with
        | inl hl => exact q.2.2 w h1 hl
        | inr hg =>
          have e : w = n := Nat.le_antisymm (Nat.le_of_lt_succ h2) hg
          rw [e]; exact hp
      · have hun : u < n := by
          cases Nat.lt_or_ge u n with
          | inl hl => exact hl
          | inr hg =>
            have e : u = n := Nat.le_antisymm (Nat.le_of_lt_succ h.1) hg
            have q := h.2.1
            rw [e, hp] at q; exact Bool.noConfusion q
        exact (last_some p n u).mpr ⟨hun, h.2.1, fun w h1 h2 => h.2.2 w h1 (Nat.lt_succ_of_lt h2)⟩

/-- A claimed last toucher is right exactly when its universal check passes at every block. -/
theorem lck_iff (p : Nat -> Bool) (n : Nat) (fl : Bool) (u : Nat) :
    (forall w', LCk p n fl u w') <-> lastB p n = clm fl u := by
  cases fl with
  | true =>
    show (forall w', u < n /\ p u = true /\ (u < w' -> w' < n -> p w' = false)) <-> lastB p n = some u
    refine Iff.intro (fun h => (last_some p n u).mpr ⟨(h 0).1, (h 0).2.1, fun w h1 h2 => (h w).2.2 h1 h2⟩) (fun h w' => ?_)
    have q := (last_some p n u).mp h
    exact ⟨q.1, q.2.1, fun h1 h2 => q.2.2 w' h1 h2⟩
  | false =>
    show (forall w', w' < n -> p w' = false) <-> lastB p n = none
    exact (last_none p n).symm

end Found.Pnp1286

#print axioms Found.Pnp1286.last_none
#print axioms Found.Pnp1286.last_some
#print axioms Found.Pnp1286.lck_iff
