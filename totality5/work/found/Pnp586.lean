/-
  T330 piece 586. found/Pnp586 -- counting bad pairs of the IMP-style tree (route W, algorithmic
  side: q6 of the IMP-style tree, the counting half without the factor 2^m).

  BadQ L n R s (v, p) says that p is an NF path for v carried by at most R rounds over the DNFs of
  L, with s round variables, distinct and below n. The code of such a pair is (the DNFs of the
  rounds padded to length R, the quadruples of the chain bits, the path bits, the code vector);
  it is injective on pairs (relQ_inj, from Pnp582.codeQ_inj; the path bits are split by the chain
  bits, sideQ_of), so for vectors with k + s stars among n variables
      #{(v, p) bad} <= ((m+1)^R (8 w)^s) (2^s cR n k)              (bad_countQ),
  where m = |L|. With R <= s/(k+1) rounds (Pnp579.rounds_le) the factor (m+1)^R replaces the
  factor 2^m of the adaptive tree (Pnp565).
    * dnfsQ, len_dnfsQ, dnfs_mem, blen, blen_info2, len_beta_bits, sideQ_of, BadQ, RelQ, code_memQ,
      bad_relQ, eqM, eqM_eq, eqM_refl, relQ_inj, bad_countQ.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp585
import found.Pnp564

namespace Found.Pnp586

open Found.Pnp337 (DNF)
open Found.Pnp343 (NF)
open Found.Pnp344 (updL)
open Found.Pnp362 (Blocks Chain pis allB)
open Found.Pnp364 (fsts fsts_len)
open Found.Pnp365 (get vecFrom len_vec)
open Found.Pnp366 (DistV stars)
open Found.Pnp368 (NodupB eqL eqL_eq eqL_refl eqP eqP_eq eqP_refl prodL len_prodL mem_prodL len_app len_map)
open Found.Pnp369 (eqOB eqOB_eq eqOB_refl VK cR len_vk vk_complete vk_sound)
open Found.Pnp371 (info2 snds)
open Found.Pnp372 (bools mem_bools)
open Found.Pnp373 (rel_le add_cancel_r len_snds eqBB eqBB_eq eqBB_refl)
open Found.Pnp434 (Qd flS unflS_flS len_flS mem_flS QL len_ql ql_complete)
open Found.Pnp438 (eqQ eqQ_eq eqQ_refl)
open Found.Pnp564 (eqNB eqNB_eq eqNB_refl)
open Found.Pnp577 (Round ChainQ allQ betas)
open Found.Pnp581 (sigsQ sideQ PBQ)
open Found.Pnp582 (codeQ_inj)
open Found.Pnp584 (codeQ_stars infoQ SzQ goodQ_of posQ len_sumQ bitsQ len_bitsQ)
open Found.Pnp585 (WL len_wl wl_complete padTo padTo_inj padTo_mem app_split eqO eqO_eq eqO_refl eqDNF
  eqDNF_eq eqDNF_refl)

/-- The DNFs of the rounds. -/
def dnfsQ : List Round -> List DNF
  | [] => []
  | (D, _, _) :: rs => D :: dnfsQ rs

theorem len_dnfsQ : forall rs : List Round, (dnfsQ rs).length = rs.length
  | [] => rfl
  | (_, _, _) :: rs => congrArg Nat.succ (len_dnfsQ rs)

theorem dnfs_mem (L : List DNF) : forall (rs : List Round) (a : Nat -> Option Bool), ChainQ L a rs ->
    forall D, D ∈ dnfsQ rs -> D ∈ L
  | [], _, _, _, h => nomatch h
  | (D, bs, beta) :: rs, a, hc, D', h => by
    have hc' : D ∈ L /\ Chain D a bs /\ fsts beta = fsts (pis bs) /\ ChainQ L (updL a beta) rs := hc
    cases Found.Pnp115.mem_cons_cases h with
    | inl e => rw [e]; exact hc'.1
    | inr h2 => exact dnfs_mem L rs _ hc'.2.2.2 D' h2

/-- The number of bits in chain bits. -/
def blen : List (List Nat × List Bool) -> Nat
  | [] => 0
  | p :: I => p.2.length + blen I

theorem blen_info2 : forall bs : Blocks, blen (info2 bs) = (pis bs).length
  | [] => rfl
  | (_, _, pi) :: bs => by
    show (snds pi).length + blen (info2 bs) = (pi ++ pis bs).length
    rw [len_snds, blen_info2 bs, len_app]

theorem len_beta_bits (bs : Blocks) (beta : List (Nat × Bool)) (h : fsts beta = fsts (pis bs)) :
    (snds beta).length = blen (info2 bs) := by
  rw [len_snds, blen_info2, ← fsts_len beta, h, fsts_len]

/-- Same DNFs, same chain bits and same path bits: same side information. -/
theorem sideQ_of (L : List DNF) : forall (rs1 rs2 : List Round) (a1 a2 : Nat -> Option Bool),
    ChainQ L a1 rs1 -> ChainQ L a2 rs2 -> dnfsQ rs1 = dnfsQ rs2 -> infoQ rs1 = infoQ rs2 ->
    bitsQ rs1 = bitsQ rs2 -> sideQ rs1 = sideQ rs2
  | [], [], _, _, _, _, _, _, _ => rfl
  | [], (_, _, _) :: _, _, _, _, _, hd, _, _ => by cases hd
  | (_, _, _) :: _, [], _, _, _, _, hd, _, _ => by cases hd
  | (D1, bs1, b1) :: rs1, (D2, bs2, b2) :: rs2, a1, a2, c1, c2, hd, hi, hb => by
    have c1' : D1 ∈ L /\ Chain D1 a1 bs1 /\ fsts b1 = fsts (pis bs1) /\ ChainQ L (updL a1 b1) rs1 := c1
    have c2' : D2 ∈ L /\ Chain D2 a2 bs2 /\ fsts b2 = fsts (pis bs2) /\ ChainQ L (updL a2 b2) rs2 := c2
    have hd' : D1 :: dnfsQ rs1 = D2 :: dnfsQ rs2 := hd
    have hi' : info2 bs1 :: infoQ rs1 = info2 bs2 :: infoQ rs2 := hi
    have hb' : snds b1 ++ bitsQ rs1 = snds b2 ++ bitsQ rs2 := hb
    have hD : D1 = D2 := (List.cons.inj hd').1
    have hI : info2 bs1 = info2 bs2 := (List.cons.inj hi').1
    have hl : (snds b1).length = (snds b2).length := by
      rw [len_beta_bits bs1 b1 c1'.2.2.1, len_beta_bits bs2 b2 c2'.2.2.1, hI]
    have sp := app_split (snds b1) (snds b2) (bitsQ rs1) (bitsQ rs2) hl hb'
    have ih := sideQ_of L rs1 rs2 _ _ c1'.2.2.2 c2'.2.2.2 (List.cons.inj hd').2 (List.cons.inj hi').2 sp.2
    show (D1, info2 bs1, snds b1) :: sideQ rs1 = (D2, info2 bs2, snds b2) :: sideQ rs2
    rw [hD, hI, sp.1, ih]

/-- A bad pair of the IMP-style tree: an NF path carried by at most R rounds with s round variables. -/
def BadQ (L : List DNF) (n R s : Nat) (x : List (Option Bool) × List (Nat × Bool)) : Prop :=
  Exists fun rs : List Round => ChainQ L (get x.1) rs /\ PBQ rs /\ SzQ rs /\ DistV (allQ rs) /\
    (allQ rs).length = s /\ rs.length <= R /\ allQ rs = fsts (betas rs) /\
    (forall u, u ∈ allQ rs -> u < n) /\ NF (get x.1) (betas rs) /\ betas rs = x.2

abbrev MQ := (List (Option DNF) × List Qd) × (List Bool × List (Option Bool))

def RelQ (L : List DNF) (n R : Nat) (x : List (Option Bool) × List (Nat × Bool)) (m : MQ) : Prop :=
  Exists fun rs : List Round => ChainQ L (get x.1) rs /\ PBQ rs /\ SzQ rs /\ (forall u, u ∈ allQ rs -> u < n) /\
    allQ rs = fsts (betas rs) /\ NF (get x.1) (betas rs) /\ rs.length <= R /\ betas rs = x.2 /\
    m = ((padTo R (dnfsQ rs), flS (infoQ rs)), (bitsQ rs, vecFrom (updL (get x.1) (sigsQ rs)) 0 n))

/-- The menu of codes. -/
def MenuQ (L : List DNF) (n k R s w : Nat) : List MQ :=
  prodL (prodL (VK n k) (WL bools s)) (prodL (QL w s) (WL (none :: L.map some) R))

theorem len_menuQ (L : List DNF) (n k R s w : Nat) :
    (MenuQ L n k R s w).length = ((L.length + 1) ^ R * (w * 4 * 2) ^ s) * (2 ^ s * cR n k) := by
  show (prodL (prodL (VK n k) (WL bools s)) (prodL (QL w s) (WL (none :: L.map some) R))).length = _
  rw [len_prodL, len_prodL, len_prodL, len_wl, len_wl, len_ql, len_vk]
  show ((L.map some).length + 1) ^ R * (w * 4 * 2) ^ s * (2 ^ s * cR n k) = _
  rw [len_map]

theorem code_memQ (L : List DNF) (n k R s w : Nat) (hw : forall D, D ∈ L -> forall t, t ∈ D -> t.length <= w)
    (v : List (Option Bool)) (hv : v ∈ VK n (k + s)) (rs : List Round) (hc : ChainQ L (get v) rs)
    (hp : PBQ rs) (hs : SzQ rs) (hd : DistV (allQ rs)) (hl : (allQ rs).length = s) (hR : rs.length <= R)
    (hlt : forall u, u ∈ allQ rs -> u < n) :
    ((padTo R (dnfsQ rs), flS (infoQ rs)), (bitsQ rs, vecFrom (updL (get v) (sigsQ rs)) 0 n)) ∈
      MenuQ L n k R s w := by
  have hsd := vk_sound n (k + s) v hv
  have hst := codeQ_stars L v n hsd.1 rs hc hd hlt
  rw [hl, hsd.2] at hst
  have hk := add_cancel_r s _ k hst
  have hc1 : vecFrom (updL (get v) (sigsQ rs)) 0 n ∈ VK n k := by
    have h0 := vk_complete (vecFrom (updL (get v) (sigsQ rs)) 0 n)
    rw [len_vec, hk] at h0
    exact h0
  have hc2 : bitsQ rs ∈ WL bools s := by
    have h0 := wl_complete bools (bitsQ rs) (fun b _ => mem_bools b)
    rw [len_bitsQ L rs (get v) hc hp, hl] at h0
    exact h0
  have hc3 : flS (infoQ rs) ∈ QL w s := by
    have h0 := ql_complete w (flS (infoQ rs)) (mem_flS w (infoQ rs) (posQ w L hw rs (get v) hc hs))
    rw [len_flS, len_sumQ rs hs hp, hl] at h0
    exact h0
  have hc4 : padTo R (dnfsQ rs) ∈ WL (none :: L.map some) R :=
    padTo_mem L R (dnfsQ rs) (dnfs_mem L rs (get v) hc) (by rw [len_dnfsQ]; exact hR)
  exact mem_prodL _ _ (mem_prodL (VK n k) _ hc1 (WL bools s) _ hc2) _ _
    (mem_prodL (QL w s) _ hc3 (WL (none :: L.map some) R) _ hc4)

theorem bad_relQ (L : List DNF) (n k R s w : Nat) (hw : forall D, D ∈ L -> forall t, t ∈ D -> t.length <= w)
    (x : List (Option Bool) × List (Nat × Bool)) (hv : x.1 ∈ VK n (k + s)) (hb : BadQ L n R s x) :
    Exists fun m => m ∈ MenuQ L n k R s w /\ RelQ L n R x m := by
  obtain ⟨rs, hc, hp, hs, hd, hl, hR, ha, hlt, hnf, hpx⟩ := hb
  exact ⟨_, code_memQ L n k R s w hw x.1 hv rs hc hp hs hd hl hR hlt,
    ⟨rs, hc, hp, hs, hlt, ha, hnf, hR, hpx, rfl⟩⟩

def eqM : MQ -> MQ -> Bool := eqP (eqP (eqL (eqO eqDNF)) (eqL eqQ)) (eqP (eqL eqBB) (eqL eqOB))

theorem eqM_eq : forall a b : MQ, eqM a b = true -> a = b :=
  eqP_eq _ _ (eqP_eq _ _ (eqL_eq _ (eqO_eq eqDNF eqDNF_eq)) (eqL_eq eqQ eqQ_eq))
    (eqP_eq _ _ (eqL_eq eqBB eqBB_eq) (eqL_eq eqOB eqOB_eq))

theorem eqM_refl : forall a : MQ, eqM a a = true :=
  eqP_refl _ _ (eqP_refl _ _ (eqL_refl _ (eqO_refl eqDNF eqDNF_refl)) (eqL_refl eqQ eqQ_refl))
    (eqP_refl _ _ (eqL_refl eqBB eqBB_refl) (eqL_refl eqOB eqOB_refl))

theorem relQ_inj (L : List DNF) (n R : Nat) (a b : List (Option Bool) × List (Nat × Bool)) (m : MQ)
    (la : a.1.length = n) (lb : b.1.length = n) (hRa : RelQ L n R a m) (hRb : RelQ L n R b m) : a = b := by
  obtain ⟨rs1, c1, p1, s1, hB1, a1, n1, r1, q1, e1⟩ := hRa
  obtain ⟨rs2, c2, p2, s2, hB2, a2, n2, r2, q2, e2⟩ := hRb
  have e := e1.symm.trans e2
  have hpad : padTo R (dnfsQ rs1) = padTo R (dnfsQ rs2) := congrArg (fun m : MQ => m.1.1) e
  have hfl : flS (infoQ rs1) = flS (infoQ rs2) := congrArg (fun m : MQ => m.1.2) e
  have hbits : bitsQ rs1 = bitsQ rs2 := congrArg (fun m : MQ => m.2.1) e
  have hc : vecFrom (updL (get a.1) (sigsQ rs1)) 0 n = vecFrom (updL (get b.1) (sigsQ rs2)) 0 n :=
    congrArg (fun m : MQ => m.2.2) e
  have hd : dnfsQ rs1 = dnfsQ rs2 :=
    padTo_inj R _ _ (by rw [len_dnfsQ]; exact r1) (by rw [len_dnfsQ]; exact r2) hpad
  have hi : infoQ rs1 = infoQ rs2 := by
    rw [← unflS_flS (infoQ rs1) (goodQ_of rs1 s1 p1), ← unflS_flS (infoQ rs2) (goodQ_of rs2 s2 p2), hfl]
  have hs := sideQ_of L rs1 rs2 _ _ c1 c2 hd hi hbits
  have r := codeQ_inj L n a.1 b.1 la lb rs1 rs2 c1 c2 p1 p2 hB1 hB2 a1 a2 n1 n2 hs hc
  cases a with
  | mk v1 w1 =>
    cases b with
    | mk v2 w2 =>
      have h1 : v1 = v2 := r.1
      have h2 : w1 = w2 := (q1.symm.trans r.2).trans q2
      rw [h1, h2]

/-- The counting half for the IMP-style tree. -/
theorem bad_countQ (L : List DNF) (n k R s w : Nat) (hw : forall D, D ∈ L -> forall t, t ∈ D -> t.length <= w)
    (P : List (List (Option Bool) × List (Nat × Bool))) (hP : NodupB (eqP (eqL eqOB) (eqL eqNB)) P)
    (hb : forall x, x ∈ P -> x.1 ∈ VK n (k + s) /\ BadQ L n R s x) :
    P.length <= ((L.length + 1) ^ R * (w * 4 * 2) ^ s) * (2 ^ s * cR n k) := by
  rw [← len_menuQ L n k R s w]
  refine rel_le (eqP (eqL eqOB) (eqL eqNB)) eqM
    (eqP_refl (eqL eqOB) (eqL eqNB) (eqL_refl eqOB eqOB_refl) (eqL_refl eqNB eqNB_refl))
    eqM_eq eqM_refl (RelQ L n R) P _ hP (fun x hx => bad_relQ L n k R s w hw x (hb x hx).1 (hb x hx).2) ?_
  intro a b m ha hb' hRa hRb
  exact relQ_inj L n R a b m (vk_sound n (k + s) a.1 (hb a ha).1).1 (vk_sound n (k + s) b.1 (hb b hb').1).1 hRa hRb

end Found.Pnp586

#print axioms Found.Pnp586.len_dnfsQ
#print axioms Found.Pnp586.dnfs_mem
#print axioms Found.Pnp586.blen_info2
#print axioms Found.Pnp586.len_beta_bits
#print axioms Found.Pnp586.sideQ_of
#print axioms Found.Pnp586.len_menuQ
#print axioms Found.Pnp586.code_memQ
#print axioms Found.Pnp586.bad_relQ
#print axioms Found.Pnp586.eqM_eq
#print axioms Found.Pnp586.eqM_refl
#print axioms Found.Pnp586.relQ_inj
#print axioms Found.Pnp586.bad_countQ
