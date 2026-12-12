/-
  T330 piece 564. found/Pnp564 -- counting bad pairs (restriction, path) (route W, algorithmic side:
  the counting half of the extended switching lemma for leaves, every DNF on the path contributing).

  BadP Ds n s (v, p) says that p is an NF path for v of length s carried by block chains over Ds in
  which every DNF contributes (as Pnp438.BadS, with the path named). The relation RelP to the
  (quadruple side information, code vector) of Pnp438 is injective on pairs by Pnp563.codeS_injP,
  so for vectors with k + s stars among n variables
      #{(v, p) bad} <= cR n k * (8 w)^s                            (bad_countP).
    * eqNB, BadP, RelP;
    * eqNB_eq, eqNB_refl, bad_relP, relP_inj, bad_countP.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp563

namespace Found.Pnp564

open Found.Pnp337 (DNF)
open Found.Pnp343 (NF)
open Found.Pnp344 (updL)
open Found.Pnp362 (Blocks)
open Found.Pnp364 (fsts)
open Found.Pnp365 (get vecFrom)
open Found.Pnp366 (DistV)
open Found.Pnp368 (NodupB eqL eqL_eq eqL_refl eqP eqP_eq eqP_refl prodL len_prodL)
open Found.Pnp369 (eqOB eqOB_eq eqOB_refl VK cR len_vk vk_sound)
open Found.Pnp373 (rel_le eqBB eqBB_eq eqBB_refl)
open Found.Pnp428 (ChainS sigsS pisS allBS)
open Found.Pnp434 (Qd flS GoodS unflS_flS QL len_ql)
open Found.Pnp435 (info2S PBS)
open Found.Pnp436 (SzS)
open Found.Pnp438 (NeS code_mem eqQ eqQ_eq eqQ_refl)
open Found.Pnp563 (beq_eq' codeS_injP)

/-- Equality test on path entries. -/
def eqNB : Nat × Bool -> Nat × Bool -> Bool := eqP Nat.beq eqBB

theorem eqNB_eq : forall a b : Nat × Bool, eqNB a b = true -> a = b :=
  eqP_eq Nat.beq eqBB beq_eq' eqBB_eq

theorem eqNB_refl : forall a : Nat × Bool, eqNB a a = true :=
  eqP_refl Nat.beq eqBB Found.Pnp10.beq_refl eqBB_refl

/-- A bad pair: an NF path of length s carried by block chains, every DNF contributing. -/
def BadP (Ds : List DNF) (n s : Nat) (x : List (Option Bool) × List (Nat × Bool)) : Prop :=
  Exists fun bss : List Blocks => ChainS Ds (get x.1) bss /\ PBS bss /\ SzS Ds bss /\ NeS bss /\
    DistV (allBS bss) /\ (pisS bss).length = s /\ allBS bss = fsts (pisS bss) /\
    (forall u, u ∈ allBS bss -> u < n) /\ NF (get x.1) (pisS bss) /\ pisS bss = x.2

def RelP (Ds : List DNF) (n : Nat) (x : List (Option Bool) × List (Nat × Bool)) (m : List Qd × List (Option Bool)) :
    Prop :=
  Exists fun bss : List Blocks => ChainS Ds (get x.1) bss /\ PBS bss /\ (forall u, u ∈ allBS bss -> u < n) /\
    GoodS (info2S bss) /\ allBS bss = fsts (pisS bss) /\ NF (get x.1) (pisS bss) /\ pisS bss = x.2 /\
    m = (flS (info2S bss), vecFrom (updL (get x.1) (sigsS bss)) 0 n)

theorem bad_relP (Ds : List DNF) (n k s w : Nat) (hw : forall D, D ∈ Ds -> forall t, t ∈ D -> t.length <= w)
    (x : List (Option Bool) × List (Nat × Bool)) (hv : x.1 ∈ VK n (k + s)) (hb : BadP Ds n s x) :
    Exists fun m => m ∈ prodL (VK n k) (QL w s) /\ RelP Ds n x m := by
  obtain ⟨bss, hc, hp, hs, hne, hd, hl, ha, hlt, hnf, hpx⟩ := hb
  have hm := code_mem Ds n k s w hw x.1 hv bss hc hp hs hne hd hl ha hlt
  exact ⟨_, hm.1, ⟨bss, hc, hp, hlt, hm.2, ha, hnf, hpx, rfl⟩⟩

theorem relP_inj (Ds : List DNF) (n : Nat) (a b : List (Option Bool) × List (Nat × Bool))
    (m : List Qd × List (Option Bool)) (la : a.1.length = n) (lb : b.1.length = n)
    (hRa : RelP Ds n a m) (hRb : RelP Ds n b m) : a = b := by
  obtain ⟨bss1, c1, p1, hB1, g1, a1, n1, q1, e1⟩ := hRa
  obtain ⟨bss2, c2, p2, hB2, g2, a2, n2, q2, e2⟩ := hRb
  have e := e1.symm.trans e2
  have hf : flS (info2S bss1) = flS (info2S bss2) := congrArg Prod.fst e
  have hc : vecFrom (updL (get a.1) (sigsS bss1)) 0 n = vecFrom (updL (get b.1) (sigsS bss2)) 0 n :=
    congrArg Prod.snd e
  have hi : info2S bss1 = info2S bss2 := by
    rw [← unflS_flS (info2S bss1) g1, ← unflS_flS (info2S bss2) g2, hf]
  have r := codeS_injP Ds n a.1 b.1 la lb bss1 bss2 c1 c2 p1 p2 hB1 hB2 a1 a2 n1 n2 hi hc
  cases a with
  | mk v1 w1 =>
    cases b with
    | mk v2 w2 =>
      have h1 : v1 = v2 := r.1
      have h2 : w1 = w2 := (q1.symm.trans r.2).trans q2
      rw [h1, h2]

/-- The counting half for leaves: bad pairs are at most cR n k (8 w)^s. -/
theorem bad_countP (Ds : List DNF) (n k s w : Nat) (hw : forall D, D ∈ Ds -> forall t, t ∈ D -> t.length <= w)
    (L : List (List (Option Bool) × List (Nat × Bool))) (hL : NodupB (eqP (eqL eqOB) (eqL eqNB)) L)
    (hb : forall x, x ∈ L -> x.1 ∈ VK n (k + s) /\ BadP Ds n s x) :
    L.length <= cR n k * (w * 4 * 2) ^ s := by
  rw [← len_vk n k, ← len_ql w s, Nat.mul_comm, ← len_prodL (VK n k) (QL w s)]
  refine rel_le (eqP (eqL eqOB) (eqL eqNB)) (eqP (eqL eqQ) (eqL eqOB))
    (eqP_refl (eqL eqOB) (eqL eqNB) (eqL_refl eqOB eqOB_refl) (eqL_refl eqNB eqNB_refl))
    (eqP_eq (eqL eqQ) (eqL eqOB) (eqL_eq eqQ eqQ_eq) (eqL_eq eqOB eqOB_eq))
    (eqP_refl (eqL eqQ) (eqL eqOB) (eqL_refl eqQ eqQ_refl) (eqL_refl eqOB eqOB_refl))
    (RelP Ds n) L _ hL (fun x hx => bad_relP Ds n k s w hw x (hb x hx).1 (hb x hx).2) ?_
  intro a b m ha hb' hRa hRb
  exact relP_inj Ds n a b m (vk_sound n (k + s) a.1 (hb a ha).1).1 (vk_sound n (k + s) b.1 (hb b hb').1).1 hRa hRb

end Found.Pnp564

#print axioms Found.Pnp564.eqNB_eq
#print axioms Found.Pnp564.eqNB_refl
#print axioms Found.Pnp564.bad_relP
#print axioms Found.Pnp564.relP_inj
#print axioms Found.Pnp564.bad_countP
