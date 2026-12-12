/-
  T330 piece 581. found/Pnp581 -- the decoder of rounds (route W, algorithmic side: q5 of the
  IMP-style tree, the code of a path determines the restriction).

  A path of seqQ is a sequence of rounds (Pnp578.seqQ_path); round j is a block chain over a DNF D_j
  from the current state with canonical answers pi_j, and the path answers beta_j on the same
  variables. The code writes the sigmas of all rounds over the restriction (sigsQ); the side
  information keeps, for every round, the DNF, the bit side information of its chain (Pnp371.info2)
  and the path bits (sideQ). The decoder decQ runs the chain decoder dec2 of Pnp371 for the round,
  which writes pi_j, and replaces pi_j by beta_j. It recovers the restriction with all path answers
  and the list of all round variables (decQ_ok).
    * sigsQ, sideQ, PBQ, decQ; onL_some, none_transfer, pb_allB, chainQ_free, sigsQ_allQ,
      decQ_congr, decQ_ok.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp580

namespace Found.Pnp581

open Found.Pnp327 (upd)
open Found.Pnp337 (DNF)
open Found.Pnp344 (updL)
open Found.Pnp351 (updL_out)
open Found.Pnp357 (updL_congr)
open Found.Pnp359 (onL onL_false onL_true)
open Found.Pnp361 (updL_app)
open Found.Pnp362 (Blocks Chain sigs pis allB mem_app_l mem_app_r mem_app_inv sigs_allB chain_free)
open Found.Pnp364 (fsts)
open Found.Pnp366 (fsts_app)
open Found.Pnp370 (PB)
open Found.Pnp371 (zipB snds zip_fs info2 dec2 dec2_congr)
open Found.Pnp427 (updL_none)
open Found.Pnp435 (dec2_okQ)
open Found.Pnp577 (Round ChainQ allQ betas)
open Found.Pnp580 (onL_fsts updL_over updL_swap)

/-- The code: the sigmas of all rounds. -/
def sigsQ : List Round -> List (Nat × Bool)
  | [] => []
  | (_, bs, _) :: rs => sigs bs ++ sigsQ rs

/-- The side information: per round, the DNF, the chain bits and the path bits. -/
def sideQ : List Round -> List (DNF × List (List Nat × List Bool) × List Bool)
  | [] => []
  | (D, bs, beta) :: rs => (D, info2 bs, snds beta) :: sideQ rs

def PBQ : List Round -> Prop
  | [] => True
  | (_, bs, _) :: rs => PB bs /\ PBQ rs

/-- The decoder of rounds. -/
def decQ : (Nat -> Option Bool) -> List (DNF × List (List Nat × List Bool) × List Bool) ->
    (Nat -> Option Bool) × List Nat
  | r, [] => (r, [])
  | r, (D, I, bb) :: rest =>
    ((decQ (updL (dec2 D r I).1 (zipB (dec2 D r I).2 bb)) rest).1,
      (dec2 D r I).2 ++ (decQ (updL (dec2 D r I).1 (zipB (dec2 D r I).2 bb)) rest).2)

theorem onL_some (v : Nat) : forall (q : List (Nat × Bool)) (a : Nat -> Option Bool), onL v q = true ->
    updL a q v = none -> False
  | [], _, h, _ => nomatch h
  | (u, c) :: q, a, h, hn => by
    cases e : onL v q with
    | true => exact onL_some v q (upd a u c) e hn
    | false =>
      have h1 := updL_out v q (upd a u c) (onL_false v q e)
      have hb : Nat.beq v u = true := by
        have h' : (Nat.beq v u || onL v q) = true := h
        rw [e] at h'
        cases eb : Nat.beq v u with
        | true => rfl
        | false => rw [eb] at h'; exact Bool.noConfusion h'
      have h2 : upd a u c v = some c := by
        show (match Nat.beq v u with
          | true => some c
          | false => a v) = some c
        rw [hb]
      have hn' : updL (upd a u c) q v = none := hn
      rw [h1, h2] at hn'
      cases hn'

theorem none_transfer (a : Nat -> Option Bool) (pi beta : List (Nat × Bool)) (h : fsts pi = fsts beta) (v : Nat)
    (hv : updL a beta v = none) : updL a pi v = none := by
  cases e : onL v beta with
  | true => exact False.elim (onL_some v beta a e hv)
  | false =>
    have e' : onL v pi = false := by rw [onL_fsts v pi beta h]; exact e
    rw [updL_out v pi a (onL_false v pi e')]
    rw [updL_out v beta a (onL_false v beta e)] at hv
    exact hv

theorem pb_allB : forall bs : Blocks, PB bs -> allB bs = fsts (pis bs)
  | [], _ => rfl
  | (t, S, pi) :: bs, h => by
    have h' : Found.Pnp353.pick t S = fsts pi /\ (pi = [] -> False) /\ PB bs := h
    show Found.Pnp353.pick t S ++ allB bs = fsts (pi ++ pis bs)
    rw [fsts_app, h'.1, pb_allB bs h'.2.2]

theorem chainQ_free (L : List DNF) : forall (rs : List Round) (a : Nat -> Option Bool), ChainQ L a rs ->
    forall v, v ∈ allQ rs -> a v = none
  | [], _, _, _, h => nomatch h
  | (D, bs, beta) :: rs, a, hc, v, hv => by
    obtain ⟨_, hch, _, hq⟩ := hc
    cases mem_app_inv (allB bs) (allQ rs) hv with
    | inl h1 => exact chain_free bs D a hch v h1
    | inr h2 => exact updL_none beta a v (chainQ_free L rs (updL a beta) hq v h2)

theorem sigsQ_allQ : forall (rs : List Round) (x : Nat × Bool), x ∈ sigsQ rs -> x.1 ∈ allQ rs
  | [], _, h => nomatch h
  | (_, bs, _) :: rs, x, h => by
    cases mem_app_inv (sigs bs) (sigsQ rs) h with
    | inl h1 => exact mem_app_l _ _ (sigs_allB bs x h1)
    | inr h2 => exact mem_app_r _ _ (sigsQ_allQ rs x h2)

theorem decQ_congr : forall (Is : List (DNF × List (List Nat × List Bool) × List Bool))
    (r r' : Nat -> Option Bool), (forall w, r w = r' w) ->
    (forall w, (decQ r Is).1 w = (decQ r' Is).1 w) /\ (decQ r Is).2 = (decQ r' Is).2
  | [], _, _, h => And.intro h rfl
  | (D, I, bb) :: rest, r, r', h => by
    have h1 := dec2_congr I D r r' h
    have h2 : forall w, updL (dec2 D r I).1 (zipB (dec2 D r I).2 bb) w =
        updL (dec2 D r' I).1 (zipB (dec2 D r' I).2 bb) w := by
      intro w
      rw [h1.2]
      exact updL_congr _ _ _ h1.1 w
    have ih := decQ_congr rest _ _ h2
    show (forall w, (decQ (updL (dec2 D r I).1 (zipB (dec2 D r I).2 bb)) rest).1 w =
        (decQ (updL (dec2 D r' I).1 (zipB (dec2 D r' I).2 bb)) rest).1 w) /\
      (dec2 D r I).2 ++ (decQ (updL (dec2 D r I).1 (zipB (dec2 D r I).2 bb)) rest).2 =
        (dec2 D r' I).2 ++ (decQ (updL (dec2 D r' I).1 (zipB (dec2 D r' I).2 bb)) rest).2
    refine And.intro ih.1 ?_
    rw [ih.2, h1.2]

/-- The decoder of rounds recovers the restriction with all path answers and all round variables. -/
theorem decQ_ok (L : List DNF) : forall (rs : List Round) (a : Nat -> Option Bool), ChainQ L a rs -> PBQ rs ->
    (forall w, (decQ (updL a (sigsQ rs)) (sideQ rs)).1 w = updL a (betas rs) w) /\
    (decQ (updL a (sigsQ rs)) (sideQ rs)).2 = allQ rs
  | [], _, _, _ => And.intro (fun _ => rfl) rfl
  | (D, bs, beta) :: rs, a, hc, hp => by
    obtain ⟨_, hch, hfs, hq⟩ := hc
    obtain ⟨hpb, hpq⟩ := hp
    have hfree : forall x, x ∈ sigsQ rs -> updL a beta x.1 = none := fun x hx =>
      chainQ_free L rs (updL a beta) hq x.1 (sigsQ_allQ rs x hx)
    have hqv : forall x, x ∈ sigsQ rs -> updL a (pis bs) x.1 = none := fun x hx =>
      none_transfer a (pis bs) beta hfs.symm x.1 (hfree x hx)
    have hd : forall x, x ∈ sigsQ rs -> onL x.1 beta = false := fun x hx => by
      cases e : onL x.1 beta with
      | false => rfl
      | true => exact False.elim (onL_some x.1 beta a e (hfree x hx))
    have ok := dec2_okQ bs D a (sigsQ rs) hch hpb hqv
    have e2 : (dec2 D (updL (updL a (sigs bs)) (sigsQ rs)) (info2 bs)).2 = fsts beta :=
      ok.2.trans ((pb_allB bs hpb).trans hfs.symm)
    have r2eq : forall w, updL (dec2 D (updL (updL a (sigs bs)) (sigsQ rs)) (info2 bs)).1
        (zipB (dec2 D (updL (updL a (sigs bs)) (sigsQ rs)) (info2 bs)).2 (snds beta)) w =
        updL (updL a beta) (sigsQ rs) w := by
      intro w
      rw [e2, zip_fs]
      refine (updL_congr beta _ _ ok.1 w).trans ?_
      refine (updL_swap (updL a (pis bs)) (sigsQ rs) beta hd w).trans ?_
      exact updL_congr (sigsQ rs) _ _ (updL_over a (pis bs) beta hfs.symm) w
    have ih := decQ_ok L rs (updL a beta) hq hpq
    have hc2 := decQ_congr (sideQ rs) _ _ r2eq
    show (forall w, (decQ (updL (dec2 D (updL a (sigs bs ++ sigsQ rs)) (info2 bs)).1
          (zipB (dec2 D (updL a (sigs bs ++ sigsQ rs)) (info2 bs)).2 (snds beta))) (sideQ rs)).1 w =
        updL a (beta ++ betas rs) w) /\
      (dec2 D (updL a (sigs bs ++ sigsQ rs)) (info2 bs)).2 ++
        (decQ (updL (dec2 D (updL a (sigs bs ++ sigsQ rs)) (info2 bs)).1
          (zipB (dec2 D (updL a (sigs bs ++ sigsQ rs)) (info2 bs)).2 (snds beta))) (sideQ rs)).2 =
        allB bs ++ allQ rs
    rw [updL_app (sigs bs) (sigsQ rs) a, updL_app beta (betas rs) a]
    refine And.intro (fun w => (hc2.1 w).trans (ih.1 w)) ?_
    rw [hc2.2, ih.2, ok.2]

end Found.Pnp581

#print axioms Found.Pnp581.onL_some
#print axioms Found.Pnp581.none_transfer
#print axioms Found.Pnp581.pb_allB
#print axioms Found.Pnp581.chainQ_free
#print axioms Found.Pnp581.sigsQ_allQ
#print axioms Found.Pnp581.decQ_congr
#print axioms Found.Pnp581.decQ_ok
