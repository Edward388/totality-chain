/-
  T330 piece 1488. found/Pnp1488 -- the hypothesis hc of Pnp1486.item_ent from the cover check
  (route (a)-2, PNP_MAP note 91 progress 115): a claim (true, u) of record r < k at block j + 1 puts
  u into the claim predecessor list prP k C (j + 1) (clm_mem, prc_mem); the cover condition
  CovW of block j + 1 then says that u is on J or has an entry in w (hc_cov). hc_cof is the same
  statement for the claims Cof read off the claim table, in the form of the hypothesis hc of
  Pnp1486.item_ent.

  mem_appL, mem_appR, prc_mem, clm_mem, hc_cov, hc_cof.
    * hc_cov, hc_cof.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1487

namespace Found.Pnp1488

open Found.Pnp741 (dflt)
open Found.Pnp1279 (lk CovW)
open Found.Pnp1286 (clm)
open Found.Pnp1287 (prC prP)
open Found.Pnp1471 (Cof)

theorem mem_appL {x : Nat} : forall (A B : List Nat), x ∈ A -> x ∈ A ++ B
  | [], _, h => nomatch h
  | _ :: A, B, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail _ (mem_appL A B h')

theorem mem_appR {x : Nat} : forall (A B : List Nat), x ∈ B -> x ∈ A ++ B
  | [], _, h => h
  | _ :: A, B, h => List.Mem.tail _ (mem_appR A B h)

/-- The default-filled claims of every record r < k are in prC C j k. -/
theorem prc_mem (C : Nat -> Nat -> Prod Bool Nat) (j : Nat) :
    forall k r e, r < k -> e < 2 -> dflt (clm (C r e).1 (C r e).2) j ∈ prC C j k
  | 0, r, _, hr, _ => absurd hr (Nat.not_lt_zero r)
  | k + 1, r, e, hr, he => by
    show _ ∈ prC C j k ++ [dflt (clm (C k 0).1 (C k 0).2) j, dflt (clm (C k 1).1 (C k 1).2) j]
    cases Nat.lt_or_ge r k with
    | inl hlt => exact mem_appL _ _ (prc_mem C j k r e hlt he)
    | inr hge =>
      have hrk : r = k := Nat.le_antisymm (Nat.le_of_lt_succ hr) hge
      cases hrk
      cases e with
      | zero => exact mem_appR _ _ (List.Mem.head _)
      | succ d =>
        cases d with
        | zero => exact mem_appR _ _ (List.Mem.tail _ (List.Mem.head _))
        | succ f => exact absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ he)) (Nat.not_lt_zero f)

/-- A claim with flag true of record r < k at block j + 1 names a member of prP k C (j + 1). -/
theorem clm_mem (k : Nat) (C : Nat -> Nat -> Nat -> Prod Bool Nat) (j r e : Nat) (hr : r < k) (he : e < 2)
    (hf : (C (j + 1) r e).1 = true) : (C (j + 1) r e).2 ∈ prP k C (j + 1) := by
  have m := prc_mem (C (j + 1)) j k r e hr he
  have hd : dflt (clm (C (j + 1) r e).1 (C (j + 1) r e).2) j = (C (j + 1) r e).2 := by
    rw [hf]; rfl
  rw [hd] at m
  exact List.Mem.tail _ m

/-- The cover condition of block j + 1 gives: a flagged claim is on J or listed in w. -/
theorem hc_cov {α : Type} (k : Nat) (C : Nat -> Nat -> Nat -> Prod Bool Nat) (J : Nat -> Bool)
    (w : List (Prod Nat α)) (j : Nat) (hcov : CovW (prP k C) J w (j + 1)) :
    forall r, r < k -> forall e, e < 2 -> (C (j + 1) r e).1 = true ->
      J (C (j + 1) r e).2 = true \/ Exists fun a => lk w (C (j + 1) r e).2 = some a := by
  intro r hr e he hf
  cases hJ : J (C (j + 1) r e).2 with
  | true => exact Or.inl rfl
  | false => exact Or.inr (hcov _ (clm_mem k C j r e hr he hf) hJ)

/-- The hypothesis hc of Pnp1486.item_ent from the cover condition, for records r < T <= kc. -/
theorem hc_cof {α : Type} (xs : List (List Bool)) (k W Wc : Nat) (Wps : Nat -> List Bool) (kc T : Nat)
    (hT : T <= kc) (J : Nat -> Bool) (w : List (Prod Nat α)) (j : Nat)
    (hcov : CovW (prP kc (Cof xs k W Wc Wps)) J w (j + 1)) :
    forall r, r < T -> forall dd, dd < 2 -> (Cof xs k W Wc Wps (j + 1) r dd).1 = true ->
      J (Cof xs k W Wc Wps (j + 1) r dd).2 = true \/
        Exists fun a => lk w (Cof xs k W Wc Wps (j + 1) r dd).2 = some a :=
  fun r hr dd hd hf => hc_cov kc (Cof xs k W Wc Wps) J w j hcov r (Nat.lt_of_lt_of_le hr hT) dd hd hf

end Found.Pnp1488

#print axioms Found.Pnp1488.mem_appL
#print axioms Found.Pnp1488.mem_appR
#print axioms Found.Pnp1488.prc_mem
#print axioms Found.Pnp1488.clm_mem
#print axioms Found.Pnp1488.hc_cov
#print axioms Found.Pnp1488.hc_cof
