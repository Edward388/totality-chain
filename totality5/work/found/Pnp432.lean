/-
  T330 piece 432. found/Pnp432 -- the code of a sequence path is injective (route W, algorithmic
  side: sixth counting piece of the extended switching lemma).

  Pnp365.code_inj for block chains over a sequence of DNFs: two restrictions over the variables
  0..n-1 with chains over the same sequence (Pnp428.ChainS), block variables below n, the same side
  information and the same code vector are equal (codeS_inj), through the sequence decoder
  (Pnp428.decS_rho).
    * codeS_none, codeS_inj.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp431

namespace Found.Pnp432

open Found.Pnp337 (DNF)
open Found.Pnp344 (updL)
open Found.Pnp351 (updL_out)
open Found.Pnp357 (clr_congr)
open Found.Pnp362 (Blocks)
open Found.Pnp365 (get vecFrom get_out vec_get vec_ext trunc)
open Found.Pnp428 (ChainS sigsS infoS allBS mem_allBS decS_congr decS_rho)

theorem codeS_none (v : List (Option Bool)) (n : Nat) (hv : v.length = n) (bss : List Blocks)
    (hB : forall u, u ∈ allBS bss -> u < n) : forall w, n <= w -> updL (get v) (sigsS bss) w = none := by
  intro w hw
  rw [updL_out w (sigsS bss) (get v) (fun x hx => ?_)]
  · exact get_out v w (by rw [hv]; exact hw)
  · cases e : Nat.beq w x.1 with
    | false => rfl
    | true =>
      have h1 : x.1 < n := hB x.1 (mem_allBS x bss hx)
      rw [← Found.Pnp329.beq_eq w x.1 e] at h1
      exact absurd hw (Nat.not_le_of_lt h1)

/-- Restrictions with chains over the same sequence, the same side information and the same code
    vector are equal. -/
theorem codeS_inj (Ds : List DNF) (n : Nat) (v1 v2 : List (Option Bool)) (h1 : v1.length = n)
    (h2 : v2.length = n) (bss1 bss2 : List Blocks) (c1 : ChainS Ds (get v1) bss1) (c2 : ChainS Ds (get v2) bss2)
    (hB1 : forall u, u ∈ allBS bss1 -> u < n) (hB2 : forall u, u ∈ allBS bss2 -> u < n)
    (hi : infoS bss1 = infoS bss2)
    (hc : vecFrom (updL (get v1) (sigsS bss1)) 0 n = vecFrom (updL (get v2) (sigsS bss2)) 0 n) :
    v1 = v2 := by
  have e1 := trunc _ n (codeS_none v1 n h1 bss1 hB1)
  have e2 := trunc _ n (codeS_none v2 n h2 bss2 hB2)
  have hcode : forall w, updL (get v1) (sigsS bss1) w = updL (get v2) (sigsS bss2) w := fun w => by
    rw [← e1 w, ← e2 w, hc]
  have hd := decS_congr (infoS bss2) Ds _ _ hcode
  have hpt : forall w, get v1 w = get v2 w := fun w => by
    rw [← decS_rho bss1 Ds (get v1) c1 w, ← decS_rho bss2 Ds (get v2) c2 w, hi]
    rw [hd.2]
    exact clr_congr _ _ hd.1 _ w
  rw [← vec_get v1, ← vec_get v2, h1, h2]
  exact vec_ext _ _ n 0 (fun i _ => hpt i)

end Found.Pnp432

#print axioms Found.Pnp432.codeS_none
#print axioms Found.Pnp432.codeS_inj
