/-
  T330 piece 445. found/Pnp445 -- the code determines the path as well (route W, algorithmic side:
  counting pairs of a restriction and a bad path, as the switching algorithm of Impagliazzo,
  Matthews and Paturi 2012, Lemma 3.3, counts its regions).

  Two restrictions with block chains over the same sequence, the same bit side information and the
  same code vector are equal (Pnp435.codeS_inj2); with distinct block variables their answer
  lists are equal too (pis_inj): the decoder returns the same block variables (allBS = fsts of the
  answers) and the same values on them (Pnp435.decS2_ok), and a list of answers on distinct
  variables is fixed by its variables and the values it gives (path_eq). So pairs (restriction,
  path) are counted like restrictions:
      #{(rho, p) : p a path of s answers, every targeted DNF contributing >= c} <=
        cnt m t * (cR n k * (8 w)^s)          (s < c (t+1); pair_count).
    * beq_symm_f, path_eq, RelP, relP_inj, BadP, pair_count.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp444

namespace Found.Pnp445

open Found.Pnp327 (upd upd_same)
open Found.Pnp337 (DNF)
open Found.Pnp344 (updL)
open Found.Pnp362 (Blocks)
open Found.Pnp364 (fsts mem_fsts)
open Found.Pnp365 (get vecFrom vec_get trunc)
open Found.Pnp366 (DistV)
open Found.Pnp368 (NodupB eqL eqL_eq eqL_refl eqP eqP_eq eqP_refl prodL len_prodL mem_prodL)
open Found.Pnp369 (eqOB eqOB_eq eqOB_refl VK cR len_vk vk_sound)
open Found.Pnp373 (rel_le eqBB eqBB_eq eqBB_refl)
open Found.Pnp428 (ChainS sigsS pisS allBS)
open Found.Pnp432 (codeS_none)
open Found.Pnp434 (Qd flS GoodS unflS_flS QL len_ql)
open Found.Pnp435 (info2S PBS decS2_ok decS2_congr codeS_inj2)
open Found.Pnp436 (SzS)
open Found.Pnp438 (code_mem eqQ eqQ_eq eqQ_refl)
open Found.Pnp439 (fz sel pmask chainS_sel pbs_fz szS_sel neS_fz pisS_fz allBS_fz sel_mem len_pmask eqBL)
open Found.Pnp442 (trues BLc cnt len_blc_cnt mem_blc)
open Found.Pnp443 (trues_wide le_of_mul_lt)

theorem beq_symm_f (x u : Nat) (h : Nat.beq x u = false) : Nat.beq u x = false := by
  cases e : Nat.beq u x with
  | false => rfl
  | true =>
    rw [Found.Pnp329.beq_eq u x e, Found.Pnp115.beq_self x] at h
    cases h

/-- A list of answers on distinct variables is fixed by its variables and the values it gives. -/
theorem path_eq : forall (p1 p2 : List (Nat × Bool)) (a : Nat -> Option Bool), fsts p1 = fsts p2 ->
    DistV (fsts p1) -> (forall w, updL a p1 w = updL a p2 w) -> p1 = p2
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, _, h, _, _ => nomatch h
  | _ :: _, [], _, h, _, _ => nomatch h
  | (u, b1) :: p1, (u2, b2) :: p2, a, hf, hd, hv => by
    have hu : u = u2 := congrArg (fun l => l.headD 0) hf
    subst hu
    have hf' : fsts p1 = fsts p2 := congrArg List.tail hf
    have hd' : (forall x, x ∈ fsts p1 -> Nat.beq x u = false) /\ DistV (fsts p1) := hd
    have out1 : forall x, x ∈ p1 -> Nat.beq u x.1 = false := fun x hx =>
      beq_symm_f x.1 u (hd'.1 x.1 (mem_fsts p1 x hx))
    have out2 : forall x, x ∈ p2 -> Nat.beq u x.1 = false := fun x hx =>
      beq_symm_f x.1 u (hd'.1 x.1 (by rw [hf']; exact mem_fsts p2 x hx))
    have hb : some b1 = some b2 := by
      have e := hv u
      have e1 : updL a ((u, b1) :: p1) u = some b1 := by
        show updL (upd a u b1) p1 u = some b1
        rw [Found.Pnp351.updL_out u p1 (upd a u b1) out1, upd_same]
      have e2 : updL a ((u, b2) :: p2) u = some b2 := by
        show updL (upd a u b2) p2 u = some b2
        rw [Found.Pnp351.updL_out u p2 (upd a u b2) out2, upd_same]
      rw [← e1, ← e2]; exact e
    have hb' : b1 = b2 := Option.some.inj hb
    rw [← hb'] at hv
    rw [hb', path_eq p1 p2 (upd a u b2) hf' hd'.2 (by rw [← hb']; exact fun w => hv w)]

/-- The relation for pairs (restriction, path). -/
def RelP (Ds : List DNF) (n : Nat) (vp : List (Option Bool) × List (Nat × Bool))
    (m : List Qd × List (Option Bool)) : Prop :=
  Exists fun bss : List Blocks => ChainS Ds (get vp.1) bss /\ PBS bss /\ (forall u, u ∈ allBS bss -> u < n) /\
    GoodS (info2S bss) /\ DistV (allBS bss) /\ allBS bss = fsts (pisS bss) /\ pisS bss = vp.2 /\
    m = (flS (info2S bss), vecFrom (updL (get vp.1) (sigsS bss)) 0 n)

theorem relP_inj (Ds : List DNF) (n : Nat) (x y : List (Option Bool) × List (Nat × Bool))
    (m : List Qd × List (Option Bool)) (lx : x.1.length = n) (ly : y.1.length = n)
    (hx : RelP Ds n x m) (hy : RelP Ds n y m) : x = y := by
  obtain ⟨bss1, c1, p1, hB1, g1, d1, a1, q1, e1⟩ := hx
  obtain ⟨bss2, c2, p2, hB2, g2, d2, a2, q2, e2⟩ := hy
  have e := e1.symm.trans e2
  have hf : flS (info2S bss1) = flS (info2S bss2) := congrArg Prod.fst e
  have hc : vecFrom (updL (get x.1) (sigsS bss1)) 0 n = vecFrom (updL (get y.1) (sigsS bss2)) 0 n :=
    congrArg Prod.snd e
  have hi : info2S bss1 = info2S bss2 := by
    rw [← unflS_flS (info2S bss1) g1, ← unflS_flS (info2S bss2) g2, hf]
  have hv : x.1 = y.1 := codeS_inj2 Ds n x.1 y.1 lx ly bss1 bss2 c1 c2 p1 p2 hB1 hB2 hi hc
  have t1 := trunc _ n (codeS_none x.1 n lx bss1 hB1)
  have t2 := trunc _ n (codeS_none y.1 n ly bss2 hB2)
  have hcode : forall w, updL (get x.1) (sigsS bss1) w = updL (get y.1) (sigsS bss2) w := fun w => by
    rw [← t1 w, ← t2 w, hc]
  have hd := decS2_congr (info2S bss2) Ds _ _ hcode
  have ok1 := decS2_ok bss1 Ds (get x.1) c1 p1
  have ok2 := decS2_ok bss2 Ds (get y.1) c2 p2
  rw [hi] at ok1
  have hall : allBS bss1 = allBS bss2 := by rw [← ok1.2, ← ok2.2, hd.2]
  have hval : forall w, updL (get x.1) (pisS bss1) w = updL (get x.1) (pisS bss2) w := fun w => by
    rw [← ok1.1 w, hd.1 w, ok2.1 w, hv]
  have hp : pisS bss1 = pisS bss2 :=
    path_eq (pisS bss1) (pisS bss2) (get x.1) (by rw [← a1, ← a2, hall]) (by rw [← a1]; exact d1) hval
  have e3 : x = (x.1, x.2) := rfl
  have e4 : y = (y.1, y.2) := rfl
  rw [e3, e4, hv, ← q1, ← q2, hp]

/-- A pair (restriction, path) whose chains have the path as answers, targeted DNFs >= c. -/
def BadP (Ds : List DNF) (n s c : Nat) (vp : List (Option Bool) × List (Nat × Bool)) : Prop :=
  Exists fun bss : List Blocks => ChainS Ds (get vp.1) bss /\ PBS bss /\ SzS Ds bss /\
    DistV (allBS bss) /\ (pisS bss).length = s /\ allBS bss = fsts (pisS bss) /\
    (forall u, u ∈ allBS bss -> u < n) /\ Found.Pnp443.WideS c bss /\ pisS bss = vp.2

theorem pair_count (Ds : List DNF) (n k s w c t : Nat) (hst : s < c * (t + 1))
    (hw : forall D, D ∈ Ds -> forall tm, tm ∈ D -> tm.length <= w)
    (L : List (List (Option Bool) × List (Nat × Bool)))
    (hL : NodupB (eqP (eqL eqOB) (eqL (eqP (fun a b => Nat.beq a b) eqBB))) L)
    (hb : forall vp, vp ∈ L -> vp.1 ∈ VK n (k + s) /\ BadP Ds n s c vp) :
    L.length <= cnt Ds.length t * (cR n k * (w * 4 * 2) ^ s) := by
  rw [← len_blc_cnt Ds.length t, ← len_vk n k, ← len_ql w s, Nat.mul_comm (VK n k).length,
    ← len_prodL (VK n k) (QL w s), ← len_prodL (prodL (VK n k) (QL w s)) (BLc Ds.length t)]
  refine rel_le (eqP (eqL eqOB) (eqL (eqP (fun a b => Nat.beq a b) eqBB)))
    (eqP eqBL (eqP (eqL eqQ) (eqL eqOB)))
    (eqP_refl _ _ (eqL_refl eqOB eqOB_refl)
      (eqL_refl _ (eqP_refl _ _ (fun a => Found.Pnp115.beq_self a) eqBB_refl)))
    (eqP_eq eqBL _ (eqL_eq eqBB eqBB_eq) (eqP_eq (eqL eqQ) (eqL eqOB) (eqL_eq eqQ eqQ_eq) (eqL_eq eqOB eqOB_eq)))
    (eqP_refl eqBL _ (eqL_refl eqBB eqBB_refl)
      (eqP_refl (eqL eqQ) (eqL eqOB) (eqL_refl eqQ eqQ_refl) (eqL_refl eqOB eqOB_refl)))
    (fun vp mm => mm.1 ∈ BLc Ds.length t /\ RelP (sel Ds mm.1) n vp mm.2) L _ hL (fun vp hv => ?_) ?_
  · obtain ⟨bss, hc, hp, hs, hd, hl, ha, hlt, hwd, hq⟩ := (hb vp hv).2
    have ht : trues (pmask Ds bss) <= t := by
      have h1 := trues_wide Ds c bss hwd
      rw [hl] at h1
      exact le_of_mul_lt c _ t s h1 hst
    have hm := mem_blc (pmask Ds bss) t ht
    rw [len_pmask] at hm
    have cm := code_mem (sel Ds (pmask Ds bss)) n k s w (fun D hD => hw D (sel_mem D Ds _ hD)) vp.1
      (hb vp hv).1 (fz bss) (chainS_sel Ds bss (get vp.1) hc) (pbs_fz bss hp) (szS_sel Ds bss hs)
      (neS_fz bss) (by rw [allBS_fz]; exact hd) (by rw [pisS_fz]; exact hl)
      (by rw [allBS_fz, pisS_fz]; exact ha) (by rw [allBS_fz]; exact hlt)
    exact ⟨(pmask Ds bss, _), mem_prodL _ _ cm.1 (BLc Ds.length t) _ hm, hm, fz bss,
      chainS_sel Ds bss (get vp.1) hc, pbs_fz bss hp, (by rw [allBS_fz]; exact hlt), cm.2,
      (by rw [allBS_fz]; exact hd), (by rw [allBS_fz, pisS_fz]; exact ha), (by rw [pisS_fz]; exact hq), rfl⟩
  · intro x y mm hx hy hRx hRy
    exact relP_inj (sel Ds mm.1) n x y mm.2 (vk_sound n (k + s) x.1 (hb x hx).1).1
      (vk_sound n (k + s) y.1 (hb y hy).1).1 hRx.2 hRy.2

end Found.Pnp445

#print axioms Found.Pnp445.beq_symm_f
#print axioms Found.Pnp445.path_eq
#print axioms Found.Pnp445.relP_inj
#print axioms Found.Pnp445.pair_count
