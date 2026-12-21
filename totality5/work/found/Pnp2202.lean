/-
  T330 piece 2202. found/Pnp2202 -- the easy-witness split by finite search (4th cell, closing step: from
  a fast check, some yes-instance among finitely many explicit inputs has no easy witness, as soon as
  "easy" is decided by a Boolean test).

  A fast check (Pnp667.FastCheck) gives c and K such that easy witnesses at the inputs zc c n,
  n <= 2^K, already contradict the hierarchy (frame_fin, by Pnp2201.hier_fin). A decidable property that
  cannot hold on all of 0..P fails at some point found by search (fin_search). So for every Boolean test
  q whose value true yields an easy witness, some yes-instance x of the diagonal language has q x = false
  (split_easy). No unbounded search and no excluded middle are used.
    * le_succ_cases, fin_search, frame_fin, split_easy.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2201
import found.Pnp667

namespace Found.Pnp2202

open Found.Pnp3 (PE pe)
open Found.Pnp9 (pow2)
open Found.Pnp4 (enc)
open Found.Pnp238 (encP)
open Found.Pnp266 (zc)
open Found.Pnp267 (Kc)
open Found.Pnp268 (Ld)
open Found.Pnp667 (Wit FastCheck wit_ld)

theorem le_succ_cases : forall (n P : Nat), n <= P + 1 -> n <= P \/ n = P + 1
  | 0, _, _ => Or.inl (Nat.zero_le _)
  | n + 1, 0, h => Or.inr (congrArg (fun k => k + 1) (Nat.le_antisymm (Nat.le_of_succ_le_succ h) (Nat.zero_le n)))
  | n + 1, P + 1, h => match le_succ_cases n P (Nat.le_of_succ_le_succ h) with
    | Or.inl h1 => Or.inl (Nat.succ_le_succ h1)
    | Or.inr h1 => Or.inr (congrArg (fun k => k + 1) h1)

theorem fin_search (p q : Nat -> Bool) : forall P : Nat,
    ((forall n, n <= P -> p n = true -> q n = true) -> False) ->
    Exists fun n => n <= P /\ p n = true /\ q n = false
  | 0, h => by
    cases hp : p 0 with
    | false => exact absurd (fun n hn hpn => by
        have e : n = 0 := Nat.le_antisymm hn (Nat.zero_le n)
        rw [e] at hpn
        rw [hp] at hpn
        exact Bool.noConfusion hpn) h
    | true =>
      cases hq : q 0 with
      | false => exact Exists.intro 0 (And.intro (Nat.le_refl 0) (And.intro hp hq))
      | true => exact absurd (fun n hn _ => by
          have e : n = 0 := Nat.le_antisymm hn (Nat.zero_le n)
          rw [e]
          exact hq) h
  | P + 1, h => by
    cases hp : p (P + 1) with
    | true =>
      cases hq : q (P + 1) with
      | false => exact Exists.intro (P + 1) (And.intro (Nat.le_refl _) (And.intro hp hq))
      | true =>
        have ⟨n, hn, h2⟩ := fin_search p q P (fun hall => h (fun n hn hpn =>
          match le_succ_cases n P hn with
          | Or.inl h1 => hall n h1 hpn
          | Or.inr h1 => by rw [h1]; exact hq))
        exact Exists.intro n (And.intro (Nat.le_trans hn (Nat.le_succ P)) h2)
    | false =>
      have ⟨n, hn, h2⟩ := fin_search p q P (fun hall => h (fun n hn hpn =>
        match le_succ_cases n P hn with
        | Or.inl h1 => hall n h1 hpn
        | Or.inr h1 => by
          rw [h1] at hpn
          rw [hp] at hpn
          exact Bool.noConfusion hpn))
      exact Exists.intro n (And.intro (Nat.le_trans hn (Nat.le_succ P)) h2)

/-- A fast check reduces the contradiction to easy witnesses on finitely many explicit inputs. -/
theorem frame_fin (A B : PE) (Ex : List Bool -> List Bool -> List Bool) (hF : FastCheck A B Ex) :
    Exists fun c : List Bool => Exists fun K : Nat =>
      (forall n, n <= pow2 K -> Ld A B (zc c n) = true ->
        Exists fun d : List Bool => d.length <= pe B (zc c n).length /\ Wit A B (zc c n) (Ex (zc c n) d)) -> False :=
  match hF with
  | Exists.intro V (Exists.intro e (Exists.intro V' hV)) =>
    Exists.intro (encP V) (Exists.intro (Kc B (encP V)) (fun hE =>
      Found.Pnp2201.hier_fin A B V e V' hV.1 hV.2.1 (fun n hn => Iff.intro
        (fun h => match hE n hn h with
          | Exists.intro d hd => Exists.intro d (And.intro hd.1 ((hV.2.2 _ d).2 hd.2)))
        (fun h => match h with
          | Exists.intro d hd => wit_ld A B _ (Ex _ d) ((hV.2.2 _ d).1 hd.2)))))

/-- The easy-witness split: a Boolean test that yields easy witnesses fails at some yes-instance. -/
theorem split_easy (A B : PE) (Ex : List Bool -> List Bool -> List Bool) (hF : FastCheck A B Ex)
    (q : List Bool -> Bool)
    (hq : forall x, q x = true -> Exists fun d : List Bool => d.length <= pe B x.length /\ Wit A B x (Ex x d)) :
    Exists fun x : List Bool => Ld A B x = true /\ q x = false :=
  match frame_fin A B Ex hF with
  | Exists.intro c (Exists.intro K hK) =>
    match fin_search (fun n => Ld A B (zc c n)) (fun n => q (zc c n)) (pow2 K)
      (fun hall => hK (fun n hn hl => hq _ (hall n hn hl))) with
    | Exists.intro n hn => Exists.intro (zc c n) hn.2

end Found.Pnp2202
#print axioms Found.Pnp2202.le_succ_cases
#print axioms Found.Pnp2202.fin_search
#print axioms Found.Pnp2202.frame_fin
#print axioms Found.Pnp2202.split_easy
