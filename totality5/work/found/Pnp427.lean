/-
  T330 piece 427. found/Pnp427 -- the decoder with a later code written on top (route W,
  algorithmic side: first counting piece of the extended switching lemma of Impagliazzo, Matthews
  and Paturi).

  In a path of the canonical tree of a sequence of DNFs (Pnp426.seqT), the blocks of one DNF are
  followed by the blocks of the next ones, whose code q writes only variables that are still free
  after the answers of the first. For a covering chain over D (Pnp362.Chain: every block covers its
  term, as on a complete path to a leaf), the decoder of Pnp361 run on the code with q on top
  returns the state extended by all answers, with the same q on top, and the list of all block
  variables (dec_okQ). This is Pnp363.dec_okL with a trailing code, the step that lets the decoders
  of the DNFs of a sequence be run one after the other.
    * updL_none, dec_okQ.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp426
import found.Pnp374

namespace Found.Pnp427

open Found.Pnp327 (upd upd_same upd_other)
open Found.Pnp329 (beq_eq)
open Found.Pnp337 (DNF)
open Found.Pnp344 (updL)
open Found.Pnp353 (pick)
open Found.Pnp358 (sig)
open Found.Pnp360 (step_find step_next)
open Found.Pnp361 (updL_app dec dec_cons dec_congr)
open Found.Pnp362 (mem_app_inv Blocks Chain sigs pis info allB sigs_allB chain_free)

/-- Writing a list never frees a variable. -/
theorem updL_none : forall (l : List (Nat × Bool)) (r : Nat -> Option Bool) (w : Nat),
    updL r l w = none -> r w = none
  | [], _, _, h => h
  | (v, b) :: l, r, w, h => by
    have h1 : upd r v b w = none := updL_none l (upd r v b) w h
    cases e : Nat.beq w v with
    | true =>
      rw [beq_eq w v e, upd_same] at h1
      nomatch h1
    | false =>
      rw [upd_other r v w b e] at h1
      exact h1

/-- The decoder of a covering chain, with a later code q on top. -/
theorem dec_okQ : forall (bs : Blocks) (D : DNF) (a : Nat -> Option Bool) (q : List (Nat × Bool)),
    Chain D a bs -> (forall x, x ∈ q -> updL a (pis bs) x.1 = none) ->
    (forall w, (dec D (updL (updL a (sigs bs)) q) (info bs)).1 w = updL (updL a (pis bs)) q w) /\
    (dec D (updL (updL a (sigs bs)) q) (info bs)).2 = allB bs
  | [], _, _, _, _, _ => And.intro (fun _ => rfl) rfl
  | (t, S, pi) :: bs, D, a, q, hc, hqv => by
    obtain ⟨D1, D2, hD, hD1, hct, hf, hB, hpiB, hBpi, hcv, hrest⟩ := hc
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
    have ih := dec_okQ bs D2 (updL a pi) q hrest hqv'
    have hc2 := dec_congr (info bs) D2
      (updL (Found.Pnp352.clr (updL (updL a (sig t (pick t S))) (sigs bs ++ q)) (pick t S)) pi)
      (updL (updL (updL a pi) (sigs bs)) q)
      (fun w => (hnext w).trans (by rw [updL_app (sigs bs) q (updL a pi)]))
    show (forall w, (dec D (updL (updL a (sig t (pick t S) ++ sigs bs)) q) ((S, pi) :: info bs)).1 w =
        updL (updL a (pi ++ pis bs)) q w) /\
      (dec D (updL (updL a (sig t (pick t S) ++ sigs bs)) q) ((S, pi) :: info bs)).2 =
        pick t S ++ allB bs
    rw [updL_app (sig t (pick t S)) (sigs bs) a, updL_app pi (pis bs) a,
      <- updL_app (sigs bs) q (updL a (sig t (pick t S))), hD,
      dec_cons D1 D2 t _ S pi (info bs) hfind]
    refine And.intro (fun w => ?_) ?_
    · exact (hc2.1 w).trans (ih.1 w)
    · show pick t S ++ _ = pick t S ++ allB bs
      rw [hc2.2, ih.2]

end Found.Pnp427

#print axioms Found.Pnp427.updL_none
#print axioms Found.Pnp427.dec_okQ
