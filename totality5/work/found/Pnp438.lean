/-
  T330 piece 438. found/Pnp438 -- counting the bad restrictions for a sequence of DNFs when every
  DNF on the path contributes a block (route W, algorithmic side: twelfth counting piece of the
  extended switching lemma).

  Pnp373.bad_count for a sequence D_1, ..., D_m. A restriction vector is bad along a sequence
  (BadS) when it has block chains over the sequence (Pnp428.ChainS) with answers of total length s,
  sizes by their DNFs (Pnp436.SzS), answers of PB shape, distinct block variables below n, and every
  block list nonempty (NeS: each DNF reached on the path contributes a block; this is the case
  counted in Impagliazzo--Matthews--Paturi 2012, Lemma 1.4). The relation to (quadruple side
  information, code vector) goes into prodL (VK n k) (QL w s) (Pnp433.codeS_stars, Pnp434), the
  pair determines the vector (Pnp434.unflS_flS, Pnp435.codeS_inj2), so
      #bad(n, k + s) <= cR n k * (8 w)^s.
  path_chainS gives the chains of BadS from a path of length s of the canonical tree of the
  sequence (Pnp436.seq_chain2, Pnp437.seqT_good); only NeS is left as a hypothesis.
    * NeS, len_info2', goodS_of, pos_S, len_sumS, BadS, RelS;
    * code_mem, bad_relS, eqQ, eqQ_eq, eqQ_refl, relS_inj, bad_countS, path_chainS.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp437

namespace Found.Pnp438

open Found.Pnp337 (Term DNF)
open Found.Pnp339 (DT vs)
open Found.Pnp341 (Follows)
open Found.Pnp344 (updL)
open Found.Pnp350 (Cst)
open Found.Pnp362 (Blocks pis)
open Found.Pnp364 (fsts fsts_len)
open Found.Pnp365 (get vecFrom len_vec)
open Found.Pnp366 (DistV)
open Found.Pnp367 (nf_dist)
open Found.Pnp368 (NodupB eqL eqL_eq eqL_refl eqP eqP_eq eqP_refl prodL len_prodL mem_prodL len_app)
open Found.Pnp369 (eqOB eqOB_eq eqOB_refl VK cR len_vk vk_complete vk_sound)
open Found.Pnp370 (PB)
open Found.Pnp371 (info2)
open Found.Pnp372 (fl len_fl GoodI)
open Found.Pnp373 (rel_le add_cancel_r info2_pos good_info2 len_info2 eqT eqT_eq eqT_refl eqBB eqBB_eq
  eqBB_refl)
open Found.Pnp426 (seqT)
open Found.Pnp428 (ChainS sigsS pisS allBS)
open Found.Pnp433 (codeS_stars)
open Found.Pnp434 (Qd flS GoodS unflS_flS len_flS mem_flS QL len_ql ql_complete)
open Found.Pnp435 (info2S PBS codeS_inj2)
open Found.Pnp436 (SzS seq_chain2)
open Found.Pnp437 (seqT_good)

/-- Every block list of the chains is nonempty. -/
def NeS : List Blocks -> Prop
  | [] => True
  | bs :: bss => 1 <= bs.length /\ NeS bss

theorem len_info2' : forall bs : Blocks, (info2 bs).length = bs.length
  | [] => rfl
  | _ :: bs => congrArg Nat.succ (len_info2' bs)

theorem goodS_of : forall (bss : List Blocks) (Ds : List DNF), SzS Ds bss -> PBS bss -> NeS bss ->
    GoodS (info2S bss)
  | [], _, _, _, _ => True.intro
  | _ :: _, [], hs, _, _ => False.elim hs
  | bs :: bss, D :: Ds, hs, hp, hne => by
    have hs' : Found.Pnp364.Sz D bs /\ SzS Ds bss := hs
    have hp' : PB bs /\ PBS bss := hp
    have hne' : 1 <= bs.length /\ NeS bss := hne
    show GoodI (info2 bs) /\ 1 <= (info2 bs).length /\ GoodS (info2S bss)
    refine ⟨good_info2 D bs hs'.1 hp'.1, ?_, goodS_of bss Ds hs'.2 hp'.2 hne'.2⟩
    rw [len_info2']; exact hne'.1

theorem pos_S (w : Nat) : forall (bss : List Blocks) (Ds : List DNF),
    (forall D, D ∈ Ds -> forall t, t ∈ D -> t.length <= w) -> SzS Ds bss ->
    forall I, I ∈ info2S bss -> forall q, q ∈ I -> forall i, i ∈ q.1 -> i < w
  | [], _, _, _, _, hI, _, _, _, _ => nomatch hI
  | _ :: _, [], _, hs, _, _, _, _, _, _ => False.elim hs
  | bs :: bss, D :: Ds, hw, hs, I, hI, q, hq, i, hi => by
    have hs' : Found.Pnp364.Sz D bs /\ SzS Ds bss := hs
    cases Found.Pnp115.mem_cons_cases hI with
    | inl e =>
      rw [e] at hq
      exact info2_pos D w (hw D (List.Mem.head Ds)) bs hs'.1 q hq i hi
    | inr h2 =>
      exact pos_S w bss Ds (fun D' hD => hw D' (List.Mem.tail D hD)) hs'.2 I h2 q hq i hi

theorem len_sumS : forall (bss : List Blocks) (Ds : List DNF), SzS Ds bss -> GoodS (info2S bss) ->
    ((info2S bss).map (fun I => (fl I).length)).foldr (fun a b => a + b) 0 = (pisS bss).length
  | [], _, _, _ => rfl
  | _ :: _, [], hs, _ => False.elim hs
  | bs :: bss, D :: Ds, hs, hg => by
    have hs' : Found.Pnp364.Sz D bs /\ SzS Ds bss := hs
    have hg' : GoodI (info2 bs) /\ 1 <= (info2 bs).length /\ GoodS (info2S bss) := hg
    show (fl (info2 bs)).length + ((info2S bss).map (fun I => (fl I).length)).foldr (fun a b => a + b) 0 =
      (pis bs ++ pisS bss).length
    rw [len_app, len_fl (info2 bs) hg'.1, len_info2 D bs hs'.1, len_sumS bss Ds hs'.2 hg'.2.2]

/-- Bad along a sequence: block chains with s answers, every DNF on the path contributing. -/
def BadS (Ds : List DNF) (n s : Nat) (v : List (Option Bool)) : Prop :=
  Exists fun bss : List Blocks => ChainS Ds (get v) bss /\ PBS bss /\ SzS Ds bss /\ NeS bss /\
    DistV (allBS bss) /\ (pisS bss).length = s /\ allBS bss = fsts (pisS bss) /\
    (forall u, u ∈ allBS bss -> u < n)

/-- The relation between a bad vector and its (quadruple side information, code vector). -/
def RelS (Ds : List DNF) (n : Nat) (v : List (Option Bool)) (m : List Qd × List (Option Bool)) : Prop :=
  Exists fun bss : List Blocks => ChainS Ds (get v) bss /\ PBS bss /\ (forall u, u ∈ allBS bss -> u < n) /\
    GoodS (info2S bss) /\ m = (flS (info2S bss), vecFrom (updL (get v) (sigsS bss)) 0 n)

/-- The (quadruple side information, code vector) of good chains lies in prodL (VK n k) (QL w s). -/
theorem code_mem (Ds : List DNF) (n k s w : Nat) (hw : forall D, D ∈ Ds -> forall t, t ∈ D -> t.length <= w)
    (v : List (Option Bool)) (hv : v ∈ VK n (k + s)) (bss : List Blocks) (hc : ChainS Ds (get v) bss)
    (hp : PBS bss) (hs : SzS Ds bss) (hne : NeS bss) (hd : DistV (allBS bss)) (hl : (pisS bss).length = s)
    (ha : allBS bss = fsts (pisS bss)) (hlt : forall u, u ∈ allBS bss -> u < n) :
    (flS (info2S bss), vecFrom (updL (get v) (sigsS bss)) 0 n) ∈ prodL (VK n k) (QL w s) /\
      GoodS (info2S bss) := by
  have hsd := vk_sound n (k + s) v hv
  have hst := codeS_stars Ds v n hsd.1 bss hc hd hlt
  rw [ha, fsts_len, hl, hsd.2] at hst
  have hk := add_cancel_r s _ k hst
  have hg := goodS_of bss Ds hs hp hne
  have hfl : (flS (info2S bss)).length = s := by
    rw [len_flS, len_sumS bss Ds hs hg, hl]
  have hc1 : vecFrom (updL (get v) (sigsS bss)) 0 n ∈ VK n k := by
    have h0 := vk_complete (vecFrom (updL (get v) (sigsS bss)) 0 n)
    rw [len_vec, hk] at h0
    exact h0
  have hc2 : flS (info2S bss) ∈ QL w s := by
    have h0 := ql_complete w (flS (info2S bss)) (mem_flS w (info2S bss) (pos_S w bss Ds hw hs))
    rw [hfl] at h0
    exact h0
  exact And.intro (mem_prodL (VK n k) _ hc1 (QL w s) (flS (info2S bss)) hc2) hg

theorem bad_relS (Ds : List DNF) (n k s w : Nat) (hw : forall D, D ∈ Ds -> forall t, t ∈ D -> t.length <= w)
    (v : List (Option Bool)) (hv : v ∈ VK n (k + s)) (hb : BadS Ds n s v) :
    Exists fun m => m ∈ prodL (VK n k) (QL w s) /\ RelS Ds n v m := by
  obtain ⟨bss, hc, hp, hs, hne, hd, hl, ha, hlt⟩ := hb
  have hm := code_mem Ds n k s w hw v hv bss hc hp hs hne hd hl ha hlt
  exact ⟨_, hm.1, ⟨bss, hc, hp, hlt, hm.2, rfl⟩⟩

/-- Equality test on quadruples. -/
def eqQ : Qd -> Qd -> Bool := eqP eqT eqBB

theorem eqQ_eq : forall a b : Qd, eqQ a b = true -> a = b := eqP_eq eqT eqBB eqT_eq eqBB_eq

theorem eqQ_refl : forall a : Qd, eqQ a a = true := eqP_refl eqT eqBB eqT_refl eqBB_refl

/-- A pair (quadruple side information, code vector) determines the vector. -/
theorem relS_inj (Ds : List DNF) (n : Nat) (a b : List (Option Bool)) (m : List Qd × List (Option Bool))
    (la : a.length = n) (lb : b.length = n) (hRa : RelS Ds n a m) (hRb : RelS Ds n b m) : a = b := by
  obtain ⟨bss1, c1, p1, hB1, g1, e1⟩ := hRa
  obtain ⟨bss2, c2, p2, hB2, g2, e2⟩ := hRb
  have e := e1.symm.trans e2
  have hf : flS (info2S bss1) = flS (info2S bss2) := congrArg Prod.fst e
  have hc : vecFrom (updL (get a) (sigsS bss1)) 0 n = vecFrom (updL (get b) (sigsS bss2)) 0 n :=
    congrArg Prod.snd e
  have hi : info2S bss1 = info2S bss2 := by
    rw [← unflS_flS (info2S bss1) g1, ← unflS_flS (info2S bss2) g2, hf]
  exact codeS_inj2 Ds n a b la lb bss1 bss2 c1 c2 p1 p2 hB1 hB2 hi hc

/-- The counting half of the extended switching lemma, every DNF on the path contributing. -/
theorem bad_countS (Ds : List DNF) (n k s w : Nat) (hw : forall D, D ∈ Ds -> forall t, t ∈ D -> t.length <= w)
    (L : List (List (Option Bool))) (hL : NodupB (eqL eqOB) L)
    (hb : forall v, v ∈ L -> v ∈ VK n (k + s) /\ BadS Ds n s v) :
    L.length <= cR n k * (w * 4 * 2) ^ s := by
  rw [← len_vk n k, ← len_ql w s, Nat.mul_comm, ← len_prodL (VK n k) (QL w s)]
  refine rel_le (eqL eqOB) (eqP (eqL eqQ) (eqL eqOB))
    (eqL_refl eqOB eqOB_refl)
    (eqP_eq (eqL eqQ) (eqL eqOB) (eqL_eq eqQ eqQ_eq) (eqL_eq eqOB eqOB_eq))
    (eqP_refl (eqL eqQ) (eqL eqOB) (eqL_refl eqQ eqQ_refl) (eqL_refl eqOB eqOB_refl))
    (RelS Ds n) L _ hL (fun v hv => bad_relS Ds n k s w hw v (hb v hv).1 (hb v hv).2) ?_
  intro a b m ha hb' hRa hRb
  exact relS_inj Ds n a b m (vk_sound n (k + s) a (hb a ha).1).1 (vk_sound n (k + s) b (hb b hb').1).1 hRa hRb

/-- A path of the canonical tree of a sequence gives the chains of BadS, all but NeS. -/
theorem path_chainS (h : (Nat -> Option Bool) -> DT) (hh : forall sigma, Exists fun c => h sigma = .leaf c)
    (Ds : List DNF) (n : Nat) (hcs : forall D, D ∈ Ds -> forall t, t ∈ D -> Cst t)
    (hn : forall D, D ∈ Ds -> forall t : Term, t ∈ D -> forall u, u ∈ vs t -> u < n)
    (rho : Nat -> Option Bool) (p : List (Nat × Bool)) (T' : DT) (hf : Follows p (seqT h Ds rho) T') :
    Exists fun bss : List Blocks => ChainS Ds rho bss /\ PBS bss /\ SzS Ds bss /\
      DistV (allBS bss) /\ (pisS bss).length = p.length /\ allBS bss = fsts (pisS bss) /\
      (forall u, u ∈ allBS bss -> u < n) := by
  obtain ⟨bss, hc, hp, hpb, hsz, ha, hv⟩ := seq_chain2 h hh Ds rho p T' hcs hf
  have hnf := seqT_good h hh Ds rho p T' hf
  refine ⟨bss, hc, hpb, hsz, ?_, by rw [hp], by rw [hp]; exact ha, fun u hu => ?_⟩
  · rw [ha]; exact nf_dist p rho hnf
  · obtain ⟨D, hD, t, ht, hut⟩ := hv u hu
    exact hn D hD t ht u hut

end Found.Pnp438

#print axioms Found.Pnp438.len_info2'
#print axioms Found.Pnp438.goodS_of
#print axioms Found.Pnp438.pos_S
#print axioms Found.Pnp438.len_sumS
#print axioms Found.Pnp438.code_mem
#print axioms Found.Pnp438.bad_relS
#print axioms Found.Pnp438.eqQ_eq
#print axioms Found.Pnp438.eqQ_refl
#print axioms Found.Pnp438.relS_inj
#print axioms Found.Pnp438.bad_countS
#print axioms Found.Pnp438.path_chainS
