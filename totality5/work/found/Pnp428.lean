/-
  T330 piece 428. found/Pnp428 -- block chains over a sequence of DNFs and their decoder
  (route W, algorithmic side: second counting piece of the extended switching lemma).

  A path of the canonical tree of a sequence D_1, D_2, ... (Pnp426.seqT) gives one block list per
  DNF: covering chains (Pnp362.Chain) for all but the last, whose path may end inside its last
  block (Pnp363.ChainL); a DNF that is already constant contributes the empty list (ChainS). The
  code is the restriction with the sigmas of all blocks of all DNFs (sigsS), the side information
  is the list of the side informations per DNF (infoS). decS runs the decoder of Pnp361 on D_1,
  then on D_2 from the state it returns, and so on. It recovers the state with all answers and the
  list of all block variables (decS_ok, through Pnp427.dec_okQ), so freeing those gives back the
  restriction (decS_rho).
    * ChainS, sigsS, pisS, infoS, allBS, decS;
    * mem_allBS, chainS_free, chainS_pis, decS_nil, decS_congr, decS_ok, decS_rho.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp427

namespace Found.Pnp428

open Found.Pnp337 (DNF)
open Found.Pnp344 (updL)
open Found.Pnp352 (memB clr)
open Found.Pnp357 (clr_congr)
open Found.Pnp361 (updL_app dec dec_congr)
open Found.Pnp362 (mem_app_l mem_app_r mem_app_inv Blocks Chain sigs pis info allB sigs_allB chain_free)
open Found.Pnp363 (ChainL chainL_free dec_okL)
open Found.Pnp427 (dec_okQ)

/-- Block chains over a sequence of DNFs: covering chains except the last. -/
def ChainS : List DNF -> (Nat -> Option Bool) -> List Blocks -> Prop
  | [], _, [] => True
  | [], _, _ :: _ => False
  | _ :: _, _, [] => True
  | D :: _, a, [bs] => ChainL D a bs
  | D :: Ds, a, bs :: b2 :: bss => Chain D a bs /\ ChainS Ds (updL a (pis bs)) (b2 :: bss)

def sigsS : List Blocks -> List (Nat × Bool)
  | [] => []
  | bs :: bss => sigs bs ++ sigsS bss

def pisS : List Blocks -> List (Nat × Bool)
  | [] => []
  | bs :: bss => pis bs ++ pisS bss

def infoS : List Blocks -> List (List (List Nat × List (Nat × Bool)))
  | [] => []
  | bs :: bss => info bs :: infoS bss

def allBS : List Blocks -> List Nat
  | [] => []
  | bs :: bss => allB bs ++ allBS bss

/-- The decoder of a sequence: one DNF after the other. -/
def decS : List DNF -> (Nat -> Option Bool) -> List (List (List Nat × List (Nat × Bool))) ->
    (Nat -> Option Bool) × List Nat
  | [], r, [] => (r, [])
  | [], r, _ :: _ => (r, [])
  | _ :: _, r, [] => (r, [])
  | D :: Ds, r, I :: Is => ((decS Ds (dec D r I).1 Is).1, (dec D r I).2 ++ (decS Ds (dec D r I).1 Is).2)

theorem decS_nil : forall (Ds : List DNF) (r : Nat -> Option Bool), decS Ds r [] = (r, [])
  | [], _ => rfl
  | _ :: _, _ => rfl

theorem mem_allBS (x : Nat × Bool) : forall bss : List Blocks, x ∈ sigsS bss -> x.1 ∈ allBS bss
  | [], h => nomatch h
  | bs :: bss, h => (mem_app_inv (sigs bs) (sigsS bss) h).elim
      (fun h1 => mem_app_l (allB bs) (allBS bss) (sigs_allB bs x h1))
      (fun h2 => mem_app_r (allB bs) (allBS bss) (mem_allBS x bss h2))

theorem chainS_free : forall (bss : List Blocks) (Ds : List DNF) (a : Nat -> Option Bool), ChainS Ds a bss ->
    forall v, v ∈ allBS bss -> a v = none
  | [], _, _, _, _, h => nomatch h
  | [_], [], _, h, _, _ => nomatch h
  | [bs], D :: _, a, h, v, hv => by
    have hv' : v ∈ allB bs ++ [] := hv
    exact (mem_app_inv (allB bs) [] hv').elim (fun h1 => chainL_free bs D a h v h1) (fun h2 => nomatch h2)
  | _ :: _ :: _, [], _, h, _, _ => nomatch h
  | bs :: b2 :: bss, D :: Ds, a, h, v, hv =>
    (mem_app_inv (allB bs) (allBS (b2 :: bss)) hv).elim
      (fun h1 => chain_free bs D a h.1 v h1)
      (fun h2 => Found.Pnp427.updL_none (pis bs) a v (chainS_free (b2 :: bss) Ds (updL a (pis bs)) h.2 v h2))

theorem chainS_pis : forall (bss : List Blocks) (Ds : List DNF) (a : Nat -> Option Bool), ChainS Ds a bss ->
    forall x, x ∈ pisS bss -> x.1 ∈ allBS bss
  | [], _, _, _, _, h => nomatch h
  | [_], [], _, h, _, _ => nomatch h
  | [bs], D :: _, a, h, x, hx => by
    have hx' : x ∈ pis bs ++ [] := hx
    exact (mem_app_inv (pis bs) [] hx').elim
      (fun h1 => mem_app_l (allB bs) [] (Found.Pnp363.chainL_pis bs D a h x h1)) (fun h2 => nomatch h2)
  | _ :: _ :: _, [], _, h, _, _ => nomatch h
  | bs :: b2 :: bss, D :: Ds, a, h, x, hx =>
    (mem_app_inv (pis bs) (pisS (b2 :: bss)) hx).elim
      (fun h1 => mem_app_l (allB bs) (allBS (b2 :: bss)) (Found.Pnp362.chain_pis bs D a h.1 x h1))
      (fun h2 => mem_app_r (allB bs) (allBS (b2 :: bss)) (chainS_pis (b2 :: bss) Ds (updL a (pis bs)) h.2 x h2))

theorem decS_congr : forall (Is : List (List (List Nat × List (Nat × Bool)))) (Ds : List DNF)
    (r r' : Nat -> Option Bool), (forall w, r w = r' w) ->
    (forall w, (decS Ds r Is).1 w = (decS Ds r' Is).1 w) /\ (decS Ds r Is).2 = (decS Ds r' Is).2
  | [], [], _, _, h => And.intro h rfl
  | [], _ :: _, _, _, h => And.intro h rfl
  | _ :: _, [], _, _, h => And.intro h rfl
  | I :: Is, D :: Ds, r, r', h => by
    have h1 := dec_congr I D r r' h
    have h2 := decS_congr Is Ds (dec D r I).1 (dec D r' I).1 h1.1
    show (forall w, (decS Ds (dec D r I).1 Is).1 w = (decS Ds (dec D r' I).1 Is).1 w) /\
      (dec D r I).2 ++ (decS Ds (dec D r I).1 Is).2 = (dec D r' I).2 ++ (decS Ds (dec D r' I).1 Is).2
    rw [h1.2, h2.2]
    exact And.intro h2.1 rfl

/-- The sequence decoder recovers the state with all answers and all block variables. -/
theorem decS_ok : forall (bss : List Blocks) (Ds : List DNF) (a : Nat -> Option Bool), ChainS Ds a bss ->
    (forall w, (decS Ds (updL a (sigsS bss)) (infoS bss)).1 w = updL a (pisS bss) w) /\
    (decS Ds (updL a (sigsS bss)) (infoS bss)).2 = allBS bss
  | [], Ds, a, _ => by
    show (forall w, (decS Ds (updL a []) []).1 w = updL a [] w) /\ (decS Ds (updL a []) []).2 = []
    rw [decS_nil Ds]
    exact And.intro (fun _ => rfl) rfl
  | [_], [], _, h => nomatch h
  | [bs], D :: Ds, a, h => by
    have ok := dec_okL bs D a h
    show (forall w, (decS Ds (dec D (updL a (sigs bs ++ [])) (info bs)).1 []).1 w = updL a (pis bs ++ []) w) /\
      (dec D (updL a (sigs bs ++ [])) (info bs)).2 ++ (decS Ds (dec D (updL a (sigs bs ++ [])) (info bs)).1 []).2 =
        allB bs ++ []
    rw [decS_nil Ds, updL_app (sigs bs) [] a, updL_app (pis bs) [] a]
    exact And.intro (fun w => ok.1 w) (congrArg (fun l => l ++ []) ok.2)
  | _ :: _ :: _, [], _, h => nomatch h
  | bs :: b2 :: bss, D :: Ds, a, h => by
    have hq : forall x, x ∈ sigsS (b2 :: bss) -> updL a (pis bs) x.1 = none := fun x hx =>
      chainS_free (b2 :: bss) Ds (updL a (pis bs)) h.2 x.1 (mem_allBS x (b2 :: bss) hx)
    have ok := dec_okQ bs D a (sigsS (b2 :: bss)) h.1 hq
    have ih := decS_ok (b2 :: bss) Ds (updL a (pis bs)) h.2
    have hc := decS_congr (infoS (b2 :: bss)) Ds
      (dec D (updL (updL a (sigs bs)) (sigsS (b2 :: bss))) (info bs)).1
      (updL (updL a (pis bs)) (sigsS (b2 :: bss))) ok.1
    show (forall w, (decS Ds (dec D (updL a (sigs bs ++ sigsS (b2 :: bss))) (info bs)).1 (infoS (b2 :: bss))).1 w =
        updL a (pis bs ++ pisS (b2 :: bss)) w) /\
      (dec D (updL a (sigs bs ++ sigsS (b2 :: bss))) (info bs)).2 ++
        (decS Ds (dec D (updL a (sigs bs ++ sigsS (b2 :: bss))) (info bs)).1 (infoS (b2 :: bss))).2 =
        allB bs ++ allBS (b2 :: bss)
    rw [updL_app (sigs bs) (sigsS (b2 :: bss)) a, updL_app (pis bs) (pisS (b2 :: bss)) a]
    refine And.intro (fun w => (hc.1 w).trans (ih.1 w)) ?_
    rw [ok.2, hc.2, ih.2]

/-- Freeing all block variables gives back the restriction. -/
theorem decS_rho (bss : List Blocks) (Ds : List DNF) (a : Nat -> Option Bool) (h : ChainS Ds a bss) :
    forall w, clr (decS Ds (updL a (sigsS bss)) (infoS bss)).1 (decS Ds (updL a (sigsS bss)) (infoS bss)).2 w
      = a w := by
  intro w
  have ok := decS_ok bss Ds a h
  rw [ok.2, clr_congr _ (updL a (pisS bss)) ok.1 (allBS bss) w]
  show (match memB w (allBS bss) with
    | true => none
    | false => updL a (pisS bss) w) = a w
  cases e : memB w (allBS bss) with
  | true => exact (chainS_free bss Ds a h w (Found.Pnp352.mem_of_memB w (allBS bss) e)).symm
  | false =>
    refine Found.Pnp351.updL_out w (pisS bss) a (fun x hx => ?_)
    cases eb : Nat.beq w x.1 with
    | false => rfl
    | true =>
      have h1 : w ∈ allBS bss := by
        rw [Found.Pnp329.beq_eq w x.1 eb]; exact chainS_pis bss Ds a h x hx
      rw [Found.Pnp352.memB_of_mem w (allBS bss) h1] at e; cases e

end Found.Pnp428

#print axioms Found.Pnp428.decS_nil
#print axioms Found.Pnp428.mem_allBS
#print axioms Found.Pnp428.chainS_free
#print axioms Found.Pnp428.chainS_pis
#print axioms Found.Pnp428.decS_congr
#print axioms Found.Pnp428.decS_ok
#print axioms Found.Pnp428.decS_rho
