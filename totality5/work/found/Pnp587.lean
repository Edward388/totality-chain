/-
  T330 piece 587. found/Pnp587 -- every path of the IMP-style tree is a bad pair (route W,
  algorithmic side: q7 of the IMP-style tree; the leaves are counted by Pnp586.bad_countQ).

  The rounds of a path (Pnp578.seqQ_path) come from Pnp577.round_chain, so every round has a chain
  of the right sizes, with PB, over variables of terms of its DNF (OkQ; PathR2, procQ_path2,
  seqQ_path2). Then the round variables are the path variables (okQ_all), they are distinct since
  the path is NF (Pnp583.seqQ_good), and below n when the DNFs are; a path of length s has at most
  R rounds when s < (k+1)(R+1) (Pnp579.rounds_le). So (v, p) is a bad pair of the IMP-style tree
  (path_badQ).
    * OkQ, PathR2, procQ_path2, seqQ_path2, okQ_szq, okQ_pbq, okQ_all, okQ_lt, len_le_R, path_badQ.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp586

namespace Found.Pnp587

open Found.Pnp337 (Term DNF)
open Found.Pnp339 (DT ct vs)
open Found.Pnp341 (Follows)
open Found.Pnp344 (updL)
open Found.Pnp345 (follows_leaf)
open Found.Pnp350 (Cst)
open Found.Pnp362 (Blocks Chain pis allB mem_app_inv)
open Found.Pnp364 (fsts fsts_len Sz)
open Found.Pnp365 (get)
open Found.Pnp366 (fsts_app)
open Found.Pnp367 (nf_dist)
open Found.Pnp370 (PB)
open Found.Pnp422 (ht)
open Found.Pnp423 (graft)
open Found.Pnp571 (lpath lpath_len)
open Found.Pnp572 (full procQ seqQ full_path)
open Found.Pnp573 (lpath_full_good)
open Found.Pnp577 (Round ChainQ allQ betas round_chain)
open Found.Pnp578 (LongL ble_false' graft_split_leaf)
open Found.Pnp579 (rounds_le)
open Found.Pnp581 (PBQ pb_allB)
open Found.Pnp583 (seqQ_good)
open Found.Pnp584 (SzQ)
open Found.Pnp586 (BadQ)

/-- Every round has a chain of the right sizes, with PB, over variables of terms of its DNF. -/
def OkQ : List Round -> Prop
  | [] => True
  | (D, bs, _) :: rs => Sz D bs /\ PB bs /\
      (forall u, u ∈ allB bs -> Exists fun t : Term => t ∈ D /\ u ∈ vs t) /\ OkQ rs

def PathR2 (L : List DNF) (k : Nat) (T : DT) (rho : Nat -> Option Bool) : Prop :=
  forall (p : List (Nat × Bool)) (c : Bool), Follows p T (.leaf c) ->
    Exists fun rs : List Round => ChainQ L rho rs /\ betas rs = p /\ LongL k rs /\ OkQ rs

theorem procQ_path2 (L : List DNF) (k : Nat) (D : DNF) (hD : D ∈ L) (hcs : forall t, t ∈ D -> Cst t)
    (cont : (Nat -> Option Bool) -> DT) (hc : forall sigma, PathR2 L k (cont sigma) sigma) :
    forall (f : Nat) (rho : Nat -> Option Bool), PathR2 L k (procQ k D cont f rho) rho
  | 0, rho => hc rho
  | f + 1, rho => by
    intro p c hf
    have hf0 : Follows p (Found.Pnp551.stepK (Nat.ble (ht (ct D rho)) k) (cont rho)
        (graft (fun r => procQ k D cont f r) (full (fsts (lpath (ct D rho)))) rho)) (.leaf c) := hf
    cases hb : Nat.ble (ht (ct D rho)) k with
    | true =>
      rw [hb] at hf0
      exact hc rho p c hf0
    | false =>
      rw [hb] at hf0
      have hf1 : Follows p (graft (fun r => procQ k D cont f r) (full (fsts (lpath (ct D rho)))) rho)
          (.leaf c) := hf0
      obtain ⟨p1, p2, c', ep, h1, h2⟩ := graft_split_leaf (fun r => procQ k D cont f r) c _ rho p
        (lpath_full_good D rho) hf1
      obtain ⟨rs, hq, hbe, hl, hok⟩ := procQ_path2 L k D hD hcs cont hc f (updL rho p1) p2 c h2
      obtain ⟨bs, hch, hpis, hsz, _, hvar, hpb⟩ := round_chain D hcs rho
      have hfs : fsts p1 = fsts (pis bs) := by
        rw [hpis]
        exact full_path _ p1 c' h1
      have hlong : k < (pis bs).length := by
        rw [hpis, lpath_len]
        exact ble_false' _ _ hb
      refine ⟨(D, bs, p1) :: rs, ⟨hD, hch, hfs, hq⟩, ?_, ⟨hlong, hl⟩, ⟨hsz, hpb, hvar, hok⟩⟩
      show p1 ++ betas rs = p
      rw [hbe, ep]

theorem seqQ_path2 (L : List DNF) (h : (Nat -> Option Bool) -> DT) (hh : forall sigma, Exists fun c => h sigma = .leaf c)
    (k fuel : Nat) (hcs : forall D, D ∈ L -> forall t, t ∈ D -> Cst t) :
    forall (Ds : List DNF), (forall D, D ∈ Ds -> D ∈ L) ->
      forall rho : Nat -> Option Bool, PathR2 L k (seqQ h k fuel Ds rho) rho
  | [], _, rho => by
    intro p c hf
    obtain ⟨c0, hc0⟩ := hh rho
    have hf' : Follows p (.leaf c0) (.leaf c) := by rw [<- hc0]; exact hf
    have hp : p = [] := follows_leaf c0 p _ hf'
    exact ⟨[], True.intro, hp.symm, True.intro, True.intro⟩
  | D :: Ds, hsub, rho =>
    procQ_path2 L k D (hsub D (List.Mem.head Ds)) (hcs D (hsub D (List.Mem.head Ds)))
      (fun r => seqQ h k fuel Ds r)
      (fun sigma => seqQ_path2 L h hh k fuel hcs Ds (fun D' hD' => hsub D' (List.Mem.tail D hD')) sigma) fuel rho

theorem okQ_szq (k : Nat) : forall rs : List Round, LongL k rs -> OkQ rs -> SzQ rs
  | [], _, _ => True.intro
  | (_, [], _) :: _, hl, _ => absurd hl.1 (Nat.not_lt_zero k)
  | (_, _ :: _, _) :: rs, hl, ho =>
    And.intro ho.1 (And.intro (Nat.succ_le_succ (Nat.zero_le _)) (okQ_szq k rs hl.2 ho.2.2.2))

theorem okQ_pbq : forall rs : List Round, OkQ rs -> PBQ rs
  | [], _ => True.intro
  | (_, _, _) :: rs, ho => And.intro ho.2.1 (okQ_pbq rs ho.2.2.2)

theorem okQ_all (L : List DNF) : forall (rs : List Round) (a : Nat -> Option Bool), ChainQ L a rs -> OkQ rs ->
    allQ rs = fsts (betas rs)
  | [], _, _, _ => rfl
  | (D, bs, beta) :: rs, a, hc, ho => by
    have hc' : D ∈ L /\ Chain D a bs /\ fsts beta = fsts (pis bs) /\ ChainQ L (updL a beta) rs := hc
    show allB bs ++ allQ rs = fsts (beta ++ betas rs)
    rw [fsts_app, pb_allB bs ho.2.1, ← hc'.2.2.1, okQ_all L rs _ hc'.2.2.2 ho.2.2.2]

theorem okQ_lt (L : List DNF) (n : Nat) (hn : forall D, D ∈ L -> forall t : Term, t ∈ D -> forall u, u ∈ vs t -> u < n) :
    forall (rs : List Round) (a : Nat -> Option Bool), ChainQ L a rs -> OkQ rs -> forall u, u ∈ allQ rs -> u < n
  | [], _, _, _, _, hu => nomatch hu
  | (D, bs, beta) :: rs, a, hc, ho, u, hu => by
    have hc' : D ∈ L /\ Chain D a bs /\ fsts beta = fsts (pis bs) /\ ChainQ L (updL a beta) rs := hc
    cases mem_app_inv (allB bs) (allQ rs) hu with
    | inl h1 =>
      obtain ⟨t, ht', hut⟩ := ho.2.2.1 u h1
      exact hn D hc'.1 t ht' u hut
    | inr h2 => exact okQ_lt L n hn rs _ hc'.2.2.2 ho.2.2.2 u h2

theorem len_le_R (k R len s : Nat) (h1 : (k + 1) * len <= s) (h2 : s < (k + 1) * (R + 1)) : len <= R := by
  cases Nat.lt_or_ge len (R + 1) with
  | inl h => exact Nat.le_of_lt_succ h
  | inr h =>
    have h3 : (k + 1) * (R + 1) <= (k + 1) * len := Nat.mul_le_mul_left (k + 1) h
    exact absurd (Nat.lt_of_lt_of_le h2 (Nat.le_trans h3 h1)) (Nat.lt_irrefl s)

/-- Every root-to-leaf path of the IMP-style tree is a bad pair. -/
theorem path_badQ (L : List DNF) (h : (Nat -> Option Bool) -> DT) (hh : forall sigma, Exists fun c => h sigma = .leaf c)
    (k fuel : Nat) (hcs : forall D, D ∈ L -> forall t, t ∈ D -> Cst t) (Ds : List DNF)
    (hsub : forall D, D ∈ Ds -> D ∈ L) (n R : Nat)
    (hn : forall D, D ∈ L -> forall t : Term, t ∈ D -> forall u, u ∈ vs t -> u < n)
    (v : List (Option Bool)) (p : List (Nat × Bool)) (c : Bool)
    (hf : Follows p (seqQ h k fuel Ds (get v)) (.leaf c)) (hR : p.length < (k + 1) * (R + 1)) :
    BadQ L n R p.length (v, p) := by
  obtain ⟨rs, hq, hbe, hl, hok⟩ := seqQ_path2 L h hh k fuel hcs Ds hsub (get v) p c hf
  have hnf := seqQ_good h hh k fuel Ds (get v) p (.leaf c) hf
  have ha := okQ_all L rs (get v) hq hok
  have hrl := rounds_le L k rs (get v) hq hl
  rw [hbe] at hrl
  refine ⟨rs, hq, okQ_pbq rs hok, okQ_szq k rs hl hok, ?_, ?_, len_le_R k R rs.length p.length hrl hR, ha,
    okQ_lt L n hn rs (get v) hq hok, by rw [hbe]; exact hnf, hbe⟩
  · rw [ha, hbe]; exact nf_dist p (get v) hnf
  · rw [ha, fsts_len, hbe]

end Found.Pnp587

#print axioms Found.Pnp587.procQ_path2
#print axioms Found.Pnp587.seqQ_path2
#print axioms Found.Pnp587.okQ_szq
#print axioms Found.Pnp587.okQ_pbq
#print axioms Found.Pnp587.okQ_all
#print axioms Found.Pnp587.okQ_lt
#print axioms Found.Pnp587.len_le_R
#print axioms Found.Pnp587.path_badQ
