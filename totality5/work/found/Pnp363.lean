/-
  T330 piece 363. found/Pnp363 -- the decoder when the last block is cut short (route W,
  algorithmic side: twenty-sixth piece toward satisfiability of bounded-depth circuits).

  A long path of the canonical tree may end inside its last block: then the term of that block is
  only partly queried and its other variables stay free. The last block's sigma still leaves the
  term not falsified (sig_notF0, no coverage needed), so the decoder finds it. ChainL is Pnp362.Chain
  where the coverage condition is asked only of blocks that are not the last; dec_okL and dec_rhoL
  are the decoding theorems for it.
    * lits_notF0, sig_notF0;
    * ChainL, chainL_free, chainL_pis;
    * dec_okL, dec_rhoL.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp362

namespace Found.Pnp363

open Found.Pnp329 (beq_eq)
open Found.Pnp335 (Ext)
open Found.Pnp337 (Term DNF)
open Found.Pnp339 (falsT litF vs Asg opp)
open Found.Pnp344 (updL)
open Found.Pnp348 (falsT_ext)
open Found.Pnp349 (firstNF_find)
open Found.Pnp350 (Cst updL_val)
open Found.Pnp351 (updL_out notF_lits)
open Found.Pnp352 (memB clr mem_of_memB memB_of_mem)
open Found.Pnp353 (pick)
open Found.Pnp357 (clr_congr)
open Found.Pnp358 (sig sgn sgn_lit sig_mem mem_sig)
open Found.Pnp359 (ext_updL_free onL)
open Found.Pnp360 (step_find step_next step_ext)
open Found.Pnp361 (updL_app dec dec_cons dec_congr)
open Found.Pnp362 (mem_app_l mem_app_r mem_app_inv Blocks sigs pis info allB sigs_allB)

/-- A term none of whose literals is falsified is not falsified. -/
theorem lits_notF0 (r : Nat -> Option Bool) : forall t : Term,
    (forall l, l ∈ t -> litF r l = false) -> falsT r t = false
  | [], _ => rfl
  | l :: t, h => by
    show (litF r l || falsT r t) = false
    rw [h l (List.Mem.head t), lits_notF0 r t (fun m hm => h m (List.Mem.tail l hm))]
    rfl

/-- Writing the block code keeps a consistent term not falsified, with no coverage condition. -/
theorem sig_notF0 (a : Nat -> Option Bool) (t : Term) (B : List Nat) (hc : Cst t)
    (hf : falsT a t = false) : falsT (updL a (sig t B)) t = false := by
  refine lits_notF0 _ t (fun l hl => ?_)
  have hsg : sgn t l.2 = l.1 := sgn_lit t hc t (fun x hx => hx) l hl
  cases eb : memB l.2 B with
  | true =>
    have hv : updL a (sig t B) l.2 = some l.1 := by
      refine updL_val l.2 l.1 (sig t B) a (fun x hx ex => ?_) (Or.inl ?_)
      · rw [(sig_mem t B x hx).2, ex, hsg]
      · have hm := mem_sig t B l.2 (mem_of_memB l.2 B eb)
        rw [hsg] at hm; exact hm
    show (match updL a (sig t B) l.2 with
      | none => false
      | some b => opp b l.1) = false
    rw [hv]
    cases l.1 with
    | true => rfl
    | false => rfl
  | false =>
    have hv : updL a (sig t B) l.2 = a l.2 := by
      refine updL_out l.2 (sig t B) a (fun x hx => ?_)
      cases ew : Nat.beq l.2 x.1 with
      | false => rfl
      | true =>
        have hx1 : x.1 ∈ B := (sig_mem t B x hx).1
        rw [← beq_eq l.2 x.1 ew] at hx1
        rw [memB_of_mem l.2 B hx1] at eb; cases eb
    show (match updL a (sig t B) l.2 with
      | none => false
      | some b => opp b l.1) = false
    rw [hv]
    exact notF_lits a t hf l hl

/-- The chain of blocks where only blocks that are not the last must cover their term. -/
def ChainL : DNF -> (Nat -> Option Bool) -> Blocks -> Prop
  | _, _, [] => True
  | D, a, (t, S, pi) :: bs =>
    Exists fun D1 : DNF => Exists fun D2 : DNF =>
      D = D1 ++ t :: D2 /\ (forall u, u ∈ D1 -> falsT a u = true) /\ Cst t /\
      falsT a t = false /\ (forall v, v ∈ pick t S -> a v = none) /\
      (forall x, x ∈ pi -> x.1 ∈ pick t S) /\ (forall v, v ∈ pick t S -> onL v pi = true) /\
      ((forall w, w ∈ vs t -> w ∈ pick t S \/ Asg a w) \/ bs = []) /\ ChainL D2 (updL a pi) bs

theorem chainL_free : forall (bs : Blocks) (D : DNF) (a : Nat -> Option Bool), ChainL D a bs ->
    forall v, v ∈ allB bs -> a v = none
  | [], _, _, _, _, h => nomatch h
  | (t, S, pi) :: bs, D, a, hc, v, hv => by
    obtain ⟨D1, D2, _, _, _, _, hB, hpiB, _, _, hrest⟩ := hc
    cases mem_app_inv _ _ hv with
    | inl h1 => exact hB v h1
    | inr h2 =>
      have h3 : updL a pi v = none := chainL_free bs D2 (updL a pi) hrest v h2
      cases e : a v with
      | none => rfl
      | some b =>
        have ex : Ext a (updL a pi) :=
          ext_updL_free a pi a (fun _ _ h => h) (fun x hx => hB x.1 (hpiB x hx))
        rw [ex v b e] at h3; cases h3

theorem chainL_pis : forall (bs : Blocks) (D : DNF) (a : Nat -> Option Bool), ChainL D a bs ->
    forall x, x ∈ pis bs -> x.1 ∈ allB bs
  | [], _, _, _, _, h => nomatch h
  | (t, S, pi) :: bs, D, a, hc, x, hx => by
    obtain ⟨D1, D2, _, _, _, _, _, hpiB, _, _, hrest⟩ := hc
    cases mem_app_inv _ _ hx with
    | inl h1 => exact mem_app_l _ _ (hpiB x h1)
    | inr h2 => exact mem_app_r _ _ (chainL_pis bs D2 (updL a pi) hrest x h2)

theorem dec_okL : forall (bs : Blocks) (D : DNF) (a : Nat -> Option Bool), ChainL D a bs ->
    (forall w, (dec D (updL a (sigs bs)) (info bs)).1 w = updL a (pis bs) w) /\
    (dec D (updL a (sigs bs)) (info bs)).2 = allB bs
  | [], _, _, _ => And.intro (fun _ => rfl) rfl
  | (t, S, pi) :: bs, D, a, hc => by
    obtain ⟨D1, D2, hD, hD1, hct, hf, hB, hpiB, hBpi, hcov, hrest⟩ := hc
    have hq : forall x, x ∈ sigs bs -> updL a pi x.1 = none := fun x hx =>
      chainL_free bs D2 (updL a pi) hrest x.1 (sigs_allB bs x hx)
    have hfind : Found.Pnp349.firstNF (updL (updL a (sig t (pick t S))) (sigs bs)) (D1 ++ t :: D2)
        = some D1.length := by
      cases hcov with
      | inl hcv => exact step_find a t (pick t S) pi (sigs bs) hB hpiB hBpi hq hct hf hcv D1 D2 hD1
      | inr hnil =>
        have hs : sigs bs = [] := by rw [hnil]; rfl
        rw [hs]
        exact firstNF_find a _
          (ext_updL_free a (sig t (pick t S)) a (fun _ _ h => h)
            (fun x hx => hB x.1 (sig_mem t (pick t S) x hx).1))
          t D2 (sig_notF0 a t (pick t S) hct hf) D1 hD1
    have hnext := step_next a t (pick t S) pi (sigs bs) hBpi hq
    have ih := dec_okL bs D2 (updL a pi) hrest
    have hc2 := dec_congr (info bs) D2
      (updL (clr (updL (updL a (sig t (pick t S))) (sigs bs)) (pick t S)) pi)
      (updL (updL a pi) (sigs bs)) hnext
    show (forall w, (dec D (updL a (sig t (pick t S) ++ sigs bs)) ((S, pi) :: info bs)).1 w =
        updL a (pi ++ pis bs) w) /\
      (dec D (updL a (sig t (pick t S) ++ sigs bs)) ((S, pi) :: info bs)).2 =
        pick t S ++ allB bs
    rw [updL_app (sig t (pick t S)) (sigs bs) a, updL_app pi (pis bs) a, hD,
      dec_cons D1 D2 t _ S pi (info bs) hfind]
    refine And.intro (fun w => ?_) ?_
    · exact (hc2.1 w).trans (ih.1 w)
    · show pick t S ++ _ = pick t S ++ allB bs
      rw [hc2.2, ih.2]

theorem dec_rhoL (bs : Blocks) (D : DNF) (a : Nat -> Option Bool) (hc : ChainL D a bs) :
    forall w, clr (dec D (updL a (sigs bs)) (info bs)).1 (dec D (updL a (sigs bs)) (info bs)).2 w
      = a w := by
  intro w
  have ok := dec_okL bs D a hc
  rw [ok.2, clr_congr _ (updL a (pis bs)) ok.1 (allB bs) w]
  show (match memB w (allB bs) with
    | true => none
    | false => updL a (pis bs) w) = a w
  cases e : memB w (allB bs) with
  | true => exact (chainL_free bs D a hc w (mem_of_memB w (allB bs) e)).symm
  | false =>
    refine updL_out w (pis bs) a (fun x hx => ?_)
    cases eb : Nat.beq w x.1 with
    | false => rfl
    | true =>
      have h1 : w ∈ allB bs := by rw [beq_eq w x.1 eb]; exact chainL_pis bs D a hc x hx
      rw [memB_of_mem w (allB bs) h1] at e; cases e

end Found.Pnp363

#print axioms Found.Pnp363.lits_notF0
#print axioms Found.Pnp363.sig_notF0
#print axioms Found.Pnp363.chainL_free
#print axioms Found.Pnp363.chainL_pis
#print axioms Found.Pnp363.dec_okL
#print axioms Found.Pnp363.dec_rhoL
