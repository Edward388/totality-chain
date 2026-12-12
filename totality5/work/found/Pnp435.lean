/-
  T330 piece 435. found/Pnp435 -- the sequence decoder reading positions and bits only (route W,
  algorithmic side: ninth counting piece of the extended switching lemma).

  Pnp428 decodes a sequence path from the side information infoS, which still carries the answers.
  As Pnp371 does for one DNF, the answers are recovered from the positions, the bits and the term
  found by the decoder: dec2_okQ is Pnp427.dec_okQ for the bit decoder dec2 (Pnp371), decS2 runs
  dec2 over the DNFs of a sequence, decS2_ok and decS2_rho recover the state and the restriction,
  and codeS_inj2 is Pnp432.codeS_inj with the bit side information info2S = map info2: two
  restrictions over 0..n-1 with block chains over the same sequence, block variables below n, the
  same bit side information and the same code vector are equal.
    * dec2_okQ, decS2, decS2_nil, info2S, PBS, decS2_congr, decS2_ok, decS2_rho, codeS_inj2.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp434

namespace Found.Pnp435

open Found.Pnp337 (DNF)
open Found.Pnp344 (updL)
open Found.Pnp352 (clr)
open Found.Pnp353 (pick)
open Found.Pnp357 (clr_congr)
open Found.Pnp358 (sig)
open Found.Pnp360 (step_find step_next)
open Found.Pnp361 (updL_app)
open Found.Pnp362 (mem_app_inv Blocks Chain sigs pis allB sigs_allB chain_free)
open Found.Pnp364 (fsts)
open Found.Pnp365 (get vecFrom vec_get vec_ext trunc)
open Found.Pnp370 (PB)
open Found.Pnp371 (snds zipB zip_fs info2 dec2 dec2_congr dec2_cons dec2_okL)
open Found.Pnp427 (updL_none)
open Found.Pnp428 (ChainS sigsS pisS allBS mem_allBS chainS_free chainS_pis)
open Found.Pnp432 (codeS_none)

/-- The bit decoder of a covering chain, with a later code q on top. -/
theorem dec2_okQ : forall (bs : Blocks) (D : DNF) (a : Nat -> Option Bool) (q : List (Nat × Bool)),
    Chain D a bs -> PB bs -> (forall x, x ∈ q -> updL a (pis bs) x.1 = none) ->
    (forall w, (dec2 D (updL (updL a (sigs bs)) q) (info2 bs)).1 w = updL (updL a (pis bs)) q w) /\
    (dec2 D (updL (updL a (sigs bs)) q) (info2 bs)).2 = allB bs
  | [], _, _, _, _, _, _ => And.intro (fun _ => rfl) rfl
  | (t, S, pi) :: bs, D, a, q, hc, hpb, hqv => by
    obtain ⟨D1, D2, hD, hD1, hct, hf, hB, hpiB, hBpi, hcv, hrest⟩ := hc
    have hpb' : pick t S = fsts pi /\ (pi = [] -> False) /\ PB bs := hpb
    have hzip : zipB (pick t S) (snds pi) = pi := by rw [hpb'.1]; exact zip_fs pi
    have hqv' : forall x, x ∈ q -> updL (updL a pi) (pis bs) x.1 = none := fun x hx => by
      have h' : updL a (pi ++ pis bs) x.1 = none := hqv x hx
      rw [updL_app pi (pis bs) a] at h'
      exact h'
    have hq : forall x, x ∈ sigs bs ++ q -> updL a pi x.1 = none := fun x hx =>
      (mem_app_inv (sigs bs) q hx).elim
        (fun h => chain_free bs D2 (updL a pi) hrest x.1 (sigs_allB bs x h))
        (fun h => updL_none (pis bs) (updL a pi) x.1 (hqv' x h))
    have hfind := step_find a t (pick t S) pi (sigs bs ++ q) hB hpiB hBpi hq hct hf hcv D1 D2 hD1
    have hnext := step_next a t (pick t S) pi (sigs bs ++ q) hBpi hq
    have ih := dec2_okQ bs D2 (updL a pi) q hrest hpb'.2.2 hqv'
    have hc2 := dec2_congr (info2 bs) D2
      (updL (clr (updL (updL a (sig t (pick t S))) (sigs bs ++ q)) (pick t S)) pi)
      (updL (updL (updL a pi) (sigs bs)) q)
      (fun w => (hnext w).trans (by rw [updL_app (sigs bs) q (updL a pi)]))
    show (forall w, (dec2 D (updL (updL a (sig t (pick t S) ++ sigs bs)) q) ((S, snds pi) :: info2 bs)).1 w =
        updL (updL a (pi ++ pis bs)) q w) /\
      (dec2 D (updL (updL a (sig t (pick t S) ++ sigs bs)) q) ((S, snds pi) :: info2 bs)).2 =
        pick t S ++ allB bs
    rw [updL_app (sig t (pick t S)) (sigs bs) a, updL_app pi (pis bs) a,
      <- updL_app (sigs bs) q (updL a (sig t (pick t S))), hD,
      dec2_cons D1 D2 t _ S (snds pi) (info2 bs) hfind, hzip]
    refine And.intro (fun w => ?_) ?_
    · exact (hc2.1 w).trans (ih.1 w)
    · show pick t S ++ _ = pick t S ++ allB bs
      rw [hc2.2, ih.2]

/-- The bit decoder of a sequence: one DNF after the other. -/
def decS2 : List DNF -> (Nat -> Option Bool) -> List (List (List Nat × List Bool)) ->
    (Nat -> Option Bool) × List Nat
  | [], r, [] => (r, [])
  | [], r, _ :: _ => (r, [])
  | _ :: _, r, [] => (r, [])
  | D :: Ds, r, I :: Is => ((decS2 Ds (dec2 D r I).1 Is).1, (dec2 D r I).2 ++ (decS2 Ds (dec2 D r I).1 Is).2)

theorem decS2_nil : forall (Ds : List DNF) (r : Nat -> Option Bool), decS2 Ds r [] = (r, [])
  | [], _ => rfl
  | _ :: _, _ => rfl

/-- The bit side information of a sequence path. -/
def info2S : List Blocks -> List (List (List Nat × List Bool))
  | [] => []
  | bs :: bss => info2 bs :: info2S bss

def PBS : List Blocks -> Prop
  | [] => True
  | bs :: bss => PB bs /\ PBS bss

theorem decS2_congr : forall (Is : List (List (List Nat × List Bool))) (Ds : List DNF)
    (r r' : Nat -> Option Bool), (forall w, r w = r' w) ->
    (forall w, (decS2 Ds r Is).1 w = (decS2 Ds r' Is).1 w) /\ (decS2 Ds r Is).2 = (decS2 Ds r' Is).2
  | [], [], _, _, h => And.intro h rfl
  | [], _ :: _, _, _, h => And.intro h rfl
  | _ :: _, [], _, _, h => And.intro h rfl
  | I :: Is, D :: Ds, r, r', h => by
    have h1 := dec2_congr I D r r' h
    have h2 := decS2_congr Is Ds (dec2 D r I).1 (dec2 D r' I).1 h1.1
    show (forall w, (decS2 Ds (dec2 D r I).1 Is).1 w = (decS2 Ds (dec2 D r' I).1 Is).1 w) /\
      (dec2 D r I).2 ++ (decS2 Ds (dec2 D r I).1 Is).2 = (dec2 D r' I).2 ++ (decS2 Ds (dec2 D r' I).1 Is).2
    rw [h1.2, h2.2]
    exact And.intro h2.1 rfl

/-- The bit decoder of a sequence recovers the state with all answers and all block variables. -/
theorem decS2_ok : forall (bss : List Blocks) (Ds : List DNF) (a : Nat -> Option Bool), ChainS Ds a bss ->
    PBS bss ->
    (forall w, (decS2 Ds (updL a (sigsS bss)) (info2S bss)).1 w = updL a (pisS bss) w) /\
    (decS2 Ds (updL a (sigsS bss)) (info2S bss)).2 = allBS bss
  | [], Ds, a, _, _ => by
    show (forall w, (decS2 Ds (updL a []) []).1 w = updL a [] w) /\ (decS2 Ds (updL a []) []).2 = []
    rw [decS2_nil Ds]
    exact And.intro (fun _ => rfl) rfl
  | [_], [], _, h, _ => nomatch h
  | [bs], D :: Ds, a, h, hp => by
    have ok := dec2_okL bs D a h hp.1
    show (forall w, (decS2 Ds (dec2 D (updL a (sigs bs ++ [])) (info2 bs)).1 []).1 w = updL a (pis bs ++ []) w) /\
      (dec2 D (updL a (sigs bs ++ [])) (info2 bs)).2 ++ (decS2 Ds (dec2 D (updL a (sigs bs ++ [])) (info2 bs)).1 []).2 =
        allB bs ++ []
    rw [decS2_nil Ds, updL_app (sigs bs) [] a, updL_app (pis bs) [] a]
    exact And.intro (fun w => ok.1 w) (congrArg (fun l => l ++ []) ok.2)
  | _ :: _ :: _, [], _, h, _ => nomatch h
  | bs :: b2 :: bss, D :: Ds, a, h, hp => by
    have hq : forall x, x ∈ sigsS (b2 :: bss) -> updL a (pis bs) x.1 = none := fun x hx =>
      chainS_free (b2 :: bss) Ds (updL a (pis bs)) h.2 x.1 (mem_allBS x (b2 :: bss) hx)
    have ok := dec2_okQ bs D a (sigsS (b2 :: bss)) h.1 hp.1 hq
    have ih := decS2_ok (b2 :: bss) Ds (updL a (pis bs)) h.2 hp.2
    have hc := decS2_congr (info2S (b2 :: bss)) Ds
      (dec2 D (updL (updL a (sigs bs)) (sigsS (b2 :: bss))) (info2 bs)).1
      (updL (updL a (pis bs)) (sigsS (b2 :: bss))) ok.1
    show (forall w, (decS2 Ds (dec2 D (updL a (sigs bs ++ sigsS (b2 :: bss))) (info2 bs)).1 (info2S (b2 :: bss))).1 w =
        updL a (pis bs ++ pisS (b2 :: bss)) w) /\
      (dec2 D (updL a (sigs bs ++ sigsS (b2 :: bss))) (info2 bs)).2 ++
        (decS2 Ds (dec2 D (updL a (sigs bs ++ sigsS (b2 :: bss))) (info2 bs)).1 (info2S (b2 :: bss))).2 =
        allB bs ++ allBS (b2 :: bss)
    rw [updL_app (sigs bs) (sigsS (b2 :: bss)) a, updL_app (pis bs) (pisS (b2 :: bss)) a]
    refine And.intro (fun w => (hc.1 w).trans (ih.1 w)) ?_
    rw [ok.2, hc.2, ih.2]

/-- Freeing all block variables gives back the restriction. -/
theorem decS2_rho (bss : List Blocks) (Ds : List DNF) (a : Nat -> Option Bool) (h : ChainS Ds a bss)
    (hp : PBS bss) :
    forall w, clr (decS2 Ds (updL a (sigsS bss)) (info2S bss)).1 (decS2 Ds (updL a (sigsS bss)) (info2S bss)).2 w
      = a w := by
  intro w
  have ok := decS2_ok bss Ds a h hp
  rw [ok.2, clr_congr _ (updL a (pisS bss)) ok.1 (allBS bss) w]
  show (match Found.Pnp352.memB w (allBS bss) with
    | true => none
    | false => updL a (pisS bss) w) = a w
  cases e : Found.Pnp352.memB w (allBS bss) with
  | true => exact (chainS_free bss Ds a h w (Found.Pnp352.mem_of_memB w (allBS bss) e)).symm
  | false =>
    refine Found.Pnp351.updL_out w (pisS bss) a (fun x hx => ?_)
    cases eb : Nat.beq w x.1 with
    | false => rfl
    | true =>
      have h1 : w ∈ allBS bss := by
        rw [Found.Pnp329.beq_eq w x.1 eb]; exact chainS_pis bss Ds a h x hx
      rw [Found.Pnp352.memB_of_mem w (allBS bss) h1] at e; cases e

/-- Same code vector and same bit side information give the same restriction. -/
theorem codeS_inj2 (Ds : List DNF) (n : Nat) (v1 v2 : List (Option Bool)) (h1 : v1.length = n)
    (h2 : v2.length = n) (bss1 bss2 : List Blocks) (c1 : ChainS Ds (get v1) bss1) (c2 : ChainS Ds (get v2) bss2)
    (p1 : PBS bss1) (p2 : PBS bss2)
    (hB1 : forall u, u ∈ allBS bss1 -> u < n) (hB2 : forall u, u ∈ allBS bss2 -> u < n)
    (hi : info2S bss1 = info2S bss2)
    (hc : vecFrom (updL (get v1) (sigsS bss1)) 0 n = vecFrom (updL (get v2) (sigsS bss2)) 0 n) :
    v1 = v2 := by
  have e1 := trunc _ n (codeS_none v1 n h1 bss1 hB1)
  have e2 := trunc _ n (codeS_none v2 n h2 bss2 hB2)
  have hcode : forall w, updL (get v1) (sigsS bss1) w = updL (get v2) (sigsS bss2) w := fun w => by
    rw [← e1 w, ← e2 w, hc]
  have hd := decS2_congr (info2S bss2) Ds _ _ hcode
  have hpt : forall w, get v1 w = get v2 w := fun w => by
    rw [← decS2_rho bss1 Ds (get v1) c1 p1 w, ← decS2_rho bss2 Ds (get v2) c2 p2 w, hi]
    rw [hd.2]
    exact clr_congr _ _ hd.1 _ w
  rw [← vec_get v1, ← vec_get v2, h1, h2]
  exact vec_ext _ _ n 0 (fun i _ => hpt i)

end Found.Pnp435

#print axioms Found.Pnp435.dec2_okQ
#print axioms Found.Pnp435.decS2_nil
#print axioms Found.Pnp435.decS2_congr
#print axioms Found.Pnp435.decS2_ok
#print axioms Found.Pnp435.decS2_rho
#print axioms Found.Pnp435.codeS_inj2
