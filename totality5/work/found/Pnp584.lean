/-
  T330 piece 584. found/Pnp584 -- the sizes of the code of rounds (route W, algorithmic side: q6 of
  the IMP-style tree, counting).

  The code of a sequence of rounds writes the round variables (fsts_sigsQ), so it has |allQ rs|
  fewer stars than the restriction when the round variables are distinct and below n
  (codeQ_stars). The chain bits of all rounds (infoQ) are good when every round has a nonempty
  chain of the right sizes (SzQ; goodQ_of), carry positions below w (posQ) and have as many
  triples as round variables (len_sumQ); the path bits of all rounds (bitsQ) have as many bits as
  round variables (len_bitsQ).
    * fsts_sigsQ, len_sigsQ, codeQ_stars, infoQ, SzQ, goodQ_of, posQ, len_sumQ, bitsQ, len_bitsQ.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp583

namespace Found.Pnp584

open Found.Pnp337 (DNF)
open Found.Pnp362 (Blocks pis allB mem_app_inv)
open Found.Pnp364 (fsts fsts_len mem_fsts Sz)
open Found.Pnp365 (get vecFrom vec_get)
open Found.Pnp366 (stars DistV stars_updL fsts_app fsts_sigs)
open Found.Pnp368 (len_app)
open Found.Pnp371 (info2 snds)
open Found.Pnp372 (fl len_fl GoodI)
open Found.Pnp373 (info2_pos good_info2 len_info2 len_snds)
open Found.Pnp434 (GoodS)
open Found.Pnp577 (Round ChainQ allQ betas)
open Found.Pnp581 (sigsQ PBQ chainQ_free pb_allB)

theorem fsts_sigsQ : forall rs : List Round, fsts (sigsQ rs) = allQ rs
  | [] => rfl
  | (_, bs, _) :: rs => by
    show fsts (Found.Pnp362.sigs bs ++ sigsQ rs) = allB bs ++ allQ rs
    rw [fsts_app, fsts_sigs, fsts_sigsQ rs]

theorem len_sigsQ (rs : List Round) : (sigsQ rs).length = (allQ rs).length := by
  rw [← fsts_len (sigsQ rs), fsts_sigsQ]

/-- The code of rounds has |allQ rs| fewer stars. -/
theorem codeQ_stars (L : List DNF) (v : List (Option Bool)) (n : Nat) (hv : v.length = n)
    (rs : List Round) (c : ChainQ L (get v) rs) (hd : DistV (allQ rs))
    (hn : forall u, u ∈ allQ rs -> u < n) :
    stars (vecFrom (Found.Pnp344.updL (get v) (sigsQ rs)) 0 n) + (allQ rs).length = stars v := by
  have e := fsts_sigsQ rs
  have hm : forall x, x ∈ sigsQ rs -> x.1 ∈ allQ rs := fun x hx => by
    rw [← e]; exact mem_fsts _ x hx
  rw [← len_sigsQ rs, stars_updL n (sigsQ rs) (get v) (by rw [e]; exact hd)
    (fun x hx => chainQ_free L rs (get v) c x.1 (hm x hx))
    (fun x hx => hn x.1 (hm x hx)), ← hv, vec_get v]

/-- The chain bits of all rounds. -/
def infoQ : List Round -> List (List (List Nat × List Bool))
  | [] => []
  | (_, bs, _) :: rs => info2 bs :: infoQ rs

/-- Every round has a nonempty chain of the right sizes. -/
def SzQ : List Round -> Prop
  | [] => True
  | (D, bs, _) :: rs => Sz D bs /\ 1 <= bs.length /\ SzQ rs

theorem len_info2' : forall bs : Blocks, (info2 bs).length = bs.length
  | [] => rfl
  | _ :: bs => congrArg Nat.succ (len_info2' bs)

theorem goodQ_of : forall rs : List Round, SzQ rs -> PBQ rs -> GoodS (infoQ rs)
  | [], _, _ => True.intro
  | (D, bs, _) :: rs, hs, hp => by
    have hs' : Sz D bs /\ 1 <= bs.length /\ SzQ rs := hs
    have hp' : Found.Pnp370.PB bs /\ PBQ rs := hp
    show GoodI (info2 bs) /\ 1 <= (info2 bs).length /\ GoodS (infoQ rs)
    refine ⟨good_info2 D bs hs'.1 hp'.1, ?_, goodQ_of rs hs'.2.2 hp'.2⟩
    rw [len_info2']; exact hs'.2.1

theorem posQ (w : Nat) (L : List DNF) (hw : forall D, D ∈ L -> forall t, t ∈ D -> t.length <= w) :
    forall (rs : List Round) (a : Nat -> Option Bool), ChainQ L a rs -> SzQ rs ->
    forall I, I ∈ infoQ rs -> forall q, q ∈ I -> forall i, i ∈ q.1 -> i < w
  | [], _, _, _, _, hI, _, _, _, _ => nomatch hI
  | (D, bs, beta) :: rs, a, hc, hs, I, hI, q, hq, i, hi => by
    have hs' : Sz D bs /\ 1 <= bs.length /\ SzQ rs := hs
    have hc' : D ∈ L /\ Found.Pnp362.Chain D a bs /\ fsts beta = fsts (pis bs) /\
        ChainQ L (Found.Pnp344.updL a beta) rs := hc
    cases Found.Pnp115.mem_cons_cases hI with
    | inl e =>
      rw [e] at hq
      exact info2_pos D w (hw D hc'.1) bs hs'.1 q hq i hi
    | inr h2 => exact posQ w L hw rs _ hc'.2.2.2 hs'.2.2 I h2 q hq i hi

theorem len_sumQ : forall rs : List Round, SzQ rs -> PBQ rs ->
    ((infoQ rs).map (fun I => (fl I).length)).foldr (fun a b => a + b) 0 = (allQ rs).length
  | [], _, _ => rfl
  | (D, bs, _) :: rs, hs, hp => by
    have hs' : Sz D bs /\ 1 <= bs.length /\ SzQ rs := hs
    have hp' : Found.Pnp370.PB bs /\ PBQ rs := hp
    show (fl (info2 bs)).length + ((infoQ rs).map (fun I => (fl I).length)).foldr (fun a b => a + b) 0 =
      (allB bs ++ allQ rs).length
    rw [len_app, len_fl (info2 bs) (good_info2 D bs hs'.1 hp'.1), len_info2 D bs hs'.1,
      len_sumQ rs hs'.2.2 hp'.2, pb_allB bs hp'.1, fsts_len]

/-- The path bits of all rounds. -/
def bitsQ : List Round -> List Bool
  | [] => []
  | (_, _, beta) :: rs => snds beta ++ bitsQ rs

theorem len_bitsQ (L : List DNF) : forall (rs : List Round) (a : Nat -> Option Bool), ChainQ L a rs -> PBQ rs ->
    (bitsQ rs).length = (allQ rs).length
  | [], _, _, _ => rfl
  | (D, bs, beta) :: rs, a, hc, hp => by
    have hc' : D ∈ L /\ Found.Pnp362.Chain D a bs /\ fsts beta = fsts (pis bs) /\
        ChainQ L (Found.Pnp344.updL a beta) rs := hc
    have hp' : Found.Pnp370.PB bs /\ PBQ rs := hp
    show (snds beta ++ bitsQ rs).length = (allB bs ++ allQ rs).length
    rw [len_app, len_app, len_snds, len_bitsQ L rs _ hc'.2.2.2 hp'.2, pb_allB bs hp'.1, ← hc'.2.2.1,
      fsts_len]

end Found.Pnp584

#print axioms Found.Pnp584.fsts_sigsQ
#print axioms Found.Pnp584.len_sigsQ
#print axioms Found.Pnp584.codeQ_stars
#print axioms Found.Pnp584.len_info2'
#print axioms Found.Pnp584.goodQ_of
#print axioms Found.Pnp584.posQ
#print axioms Found.Pnp584.len_sumQ
#print axioms Found.Pnp584.len_bitsQ
