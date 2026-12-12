/-
  T330 piece 148. found/Pnp148 -- the first term found by the decoder (proof complexity ladder,
  step 3: bounded-depth Frege).

  Let H be a matching (Compat H H) containing the restriction r and the current path P. A branch
  of the canonical tree ct (rmap r F') P either is the false leaf with every term inconsistent
  with P, or it starts with a segment: G = G1 ++ tau :: G2, the terms of G1 are inconsistent with
  P, tau is consistent and the branch is a branch of the query part of tau (ct_seg). The term tau
  comes from a term t0 of F' consistent with r, tau = diffP t0 r (rmap_split), and every term of
  F' before t0 is not contained in H: it is inconsistent with r or its restriction is
  inconsistent with P (first_seg). So if t0 lies in H, the first term of F0 ++ F' contained in H
  is t0 (when the terms of F0 are not contained in H). Proved:
    * notsub_of, incons_notsub: a term with a pair conflicting with a pair of H is not in H;
    * mat_of_matchedB, matched_notsub: a term whose vertices are all matched in P but which is
      not contained in P is not contained in H;
    * app_assoc', rmap_split, ct_seg, first_seg.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp147

namespace Found.Pnp148

open Found.Pnp115 (anyL mem_cons_cases beq_eq)
open Found.Pnp116 (mem_app mem_app_l mem_app_r anyL_ex)
open Found.Pnp133 (Cons Compat)
open Found.Pnp136 (MT brs)
open Found.Pnp139 (bsel usedP usedH)
open Found.Pnp141 (vtx subB consB ct qv)
open Found.Pnp142 (subB_mem consB_false Mat end_inc)
open Found.Pnp146 (diffP rmap firstSub firstSub_eq mem_diffP matchedB)

/-- A term with a pair conflicting with a pair of the matching H is not contained in H. -/
theorem notsub_of (t H : List (Nat × Nat)) (hH : Compat H H) (a b : Nat × Nat) (ha : a ∈ t) (hb : b ∈ H)
    (hn : Not (Cons a b)) : subB t H = false := by
  cases e : subB t H with
  | false => rfl
  | true => exact absurd (hH a (subB_mem t H e a ha) b hb) hn

theorem incons_notsub (P u H : List (Nat × Nat)) (hH : Compat H H) (hP : forall c, c ∈ P -> c ∈ H)
    (hc : consB P u = false) : subB u H = false := by
  cases consB_false P u hc with
  | intro a ha =>
    cases ha.2 with
    | intro b hb => exact notsub_of u H hH a b ha.1 (hP b hb.1) hb.2

theorem mat_of_matchedB (v : Bool × Nat) (P : List (Nat × Nat)) (h : matchedB v P = true) : Mat v P := by
  cases v with
  | mk b n =>
    cases b with
    | true =>
      cases anyL_ex (fun x : Nat × Nat => Nat.beq x.1 n) P h with
      | intro c hc =>
        exact And.intro (fun _ => Exists.intro c (And.intro hc.1 (beq_eq c.1 n hc.2))) (fun f => Bool.noConfusion f)
    | false =>
      cases anyL_ex (fun x : Nat × Nat => Nat.beq x.2 n) P h with
      | intro c hc =>
        exact And.intro (fun f => Bool.noConfusion f) (fun _ => Exists.intro c (And.intro hc.1 (beq_eq c.2 n hc.2)))

/-- A term whose vertices are all matched in P but which is not contained in P is not in H. -/
theorem matched_notsub (u P H : List (Nat × Nat)) (hH : Compat H H) (hP : forall c, c ∈ P -> c ∈ H)
    (hm : forall v, v ∈ vtx u -> matchedB v P = true) (hs : subB u P = false) : subB u H = false := by
  cases end_inc u P (fun v hv => mat_of_matchedB v P (hm v hv)) hs with
  | intro a ha =>
    cases ha.2 with
    | intro b hb => exact notsub_of u H hH a b ha.1 (hP b hb.1) hb.2

theorem app_assoc' {α : Type} : forall (A B C : List α), A ++ (B ++ C) = (A ++ B) ++ C
  | [], _, _ => rfl
  | a :: A, B, C => congrArg (List.cons a) (app_assoc' A B C)

/-- A term of the restricted DNF comes from a term of F consistent with r. -/
theorem rmap_split (r : List (Nat × Nat)) : forall (F : List (List (Nat × Nat))) (G1 G2 : List (List (Nat × Nat)))
    (tau : List (Nat × Nat)), rmap r F = G1 ++ tau :: G2 ->
    Exists fun F1 : List (List (Nat × Nat)) => Exists fun t0 : List (Nat × Nat) => Exists fun F2 : List (List (Nat × Nat)) =>
      F = F1 ++ t0 :: F2 /\ consB r t0 = true /\ tau = diffP t0 r /\ G2 = rmap r F2 /\
      (forall u, u ∈ F1 -> consB r u = false \/ diffP u r ∈ G1)
  | [], G1, G2, tau, h => by
    cases G1 with
    | nil => exact nomatch (h : ([] : List (List (Nat × Nat))) = tau :: G2)
    | cons g G1' => exact nomatch (h : ([] : List (List (Nat × Nat))) = g :: (G1' ++ tau :: G2))
  | t :: F, G1, G2, tau, h => by
    have h1 : bsel (consB r t) (diffP t r :: rmap r F) (rmap r F) = G1 ++ tau :: G2 := h
    cases e : consB r t with
    | false =>
      rw [e] at h1
      cases rmap_split r F G1 G2 tau h1 with
      | intro F1 hF =>
        cases hF with
        | intro t0 hF =>
          cases hF with
          | intro F2 hF =>
            refine Exists.intro (t :: F1) (Exists.intro t0 (Exists.intro F2 (And.intro ?_
              (And.intro hF.2.1 (And.intro hF.2.2.1 (And.intro hF.2.2.2.1 (fun u hu => ?_)))))))
            · rw [hF.1]; rfl
            · cases mem_cons_cases hu with
              | inl q => rw [q]; exact Or.inl e
              | inr h2 => exact hF.2.2.2.2 u h2
    | true =>
      rw [e] at h1
      cases G1 with
      | nil =>
        have h2 : diffP t r :: rmap r F = tau :: G2 := h1
        injection h2 with a b
        exact Exists.intro [] (Exists.intro t (Exists.intro F (And.intro rfl (And.intro e
          (And.intro a.symm (And.intro b.symm (fun u hu => nomatch hu)))))))
      | cons g G1' =>
        have h2 : diffP t r :: rmap r F = g :: (G1' ++ tau :: G2) := h1
        injection h2 with a b
        cases rmap_split r F G1' G2 tau b with
        | intro F1 hF =>
          cases hF with
          | intro t0 hF =>
            cases hF with
            | intro F2 hF =>
              refine Exists.intro (t :: F1) (Exists.intro t0 (Exists.intro F2 (And.intro ?_
                (And.intro hF.2.1 (And.intro hF.2.2.1 (And.intro hF.2.2.2.1 (fun u hu => ?_)))))))
              · rw [hF.1]; rfl
              · cases mem_cons_cases hu with
                | inl q => rw [q, a]; exact Or.inr (List.Mem.head _)
                | inr h3 =>
                  cases hF.2.2.2.2 u h3 with
                  | inl c1 => exact Or.inl c1
                  | inr c2 => exact Or.inr (List.Mem.tail g c2)

/-- The first segment of a branch of the canonical tree. -/
theorem ct_seg (Pg Hl : List Nat) : forall (G : List (List (Nat × Nat))) (p : List (Nat × Nat)) (x : List (Nat × Nat) × Bool),
    x ∈ brs (ct Pg Hl G p) ->
    (x = ([], false) /\ forall u, u ∈ G -> consB p u = false) \/
    (Exists fun G1 : List (List (Nat × Nat)) => Exists fun tau : List (Nat × Nat) => Exists fun G2 : List (List (Nat × Nat)) =>
      G = G1 ++ tau :: G2 /\ (forall u, u ∈ G1 -> consB p u = false) /\ consB p tau = true /\
      x ∈ brs (qv Pg Hl (fun p' => ct Pg Hl G2 p') tau (vtx tau) p))
  | [], p, x, hx => by
    have hx' : x ∈ [(([] : List (Nat × Nat)), false)] := hx
    cases mem_cons_cases hx' with
    | inr h2 => exact nomatch h2
    | inl ex => exact Or.inl (And.intro ex (fun u hu => nomatch hu))
  | tau :: G, p, x, hx => by
    have hx' : x ∈ brs (bsel (consB p tau) (qv Pg Hl (fun p' => ct Pg Hl G p') tau (vtx tau) p) (ct Pg Hl G p)) := hx
    cases e : consB p tau with
    | true =>
      rw [e] at hx'
      exact Or.inr (Exists.intro [] (Exists.intro tau (Exists.intro G (And.intro rfl (And.intro (fun u hu => nomatch hu)
        (And.intro e hx'))))))
    | false =>
      rw [e] at hx'
      cases ct_seg Pg Hl G p x hx' with
      | inl h0 =>
        refine Or.inl (And.intro h0.1 (fun u hu => ?_))
        cases mem_cons_cases hu with
        | inl q => rw [q]; exact e
        | inr h2 => exact h0.2 u h2
      | inr h1 =>
        cases h1 with
        | intro G1 h1 =>
          cases h1 with
          | intro tau' h1 =>
            cases h1 with
            | intro G2 h1 =>
              refine Or.inr (Exists.intro (tau :: G1) (Exists.intro tau' (Exists.intro G2 (And.intro ?_
                (And.intro (fun u hu => ?_) h1.2.2)))))
              · rw [h1.1]; rfl
              · cases mem_cons_cases hu with
                | inl q => rw [q]; exact e
                | inr h2 => exact h1.2.1 u h2

/-- The first term of the hybrid H in F0 ++ F' is the source t0 of the processed term. -/
theorem first_seg (r P H : List (Nat × Nat)) (hH : Compat H H) (hr : forall c, c ∈ r -> c ∈ H)
    (hP : forall c, c ∈ P -> c ∈ H) (F0 F' : List (List (Nat × Nat))) (h0 : forall u, u ∈ F0 -> subB u H = false)
    (G1 G2 : List (List (Nat × Nat))) (tau : List (Nat × Nat)) (hG : rmap r F' = G1 ++ tau :: G2)
    (hG1 : forall u, u ∈ G1 -> consB P u = false) :
    Exists fun F1 : List (List (Nat × Nat)) => Exists fun t0 : List (Nat × Nat) => Exists fun F2 : List (List (Nat × Nat)) =>
      F' = F1 ++ t0 :: F2 /\ consB r t0 = true /\ tau = diffP t0 r /\ G2 = rmap r F2 /\
      (forall u, u ∈ F0 ++ F1 -> subB u H = false) /\
      (subB t0 H = true -> firstSub H (F0 ++ F') = some t0) := by
  cases rmap_split r F' G1 G2 tau hG with
  | intro F1 hF =>
    cases hF with
    | intro t0 hF =>
      cases hF with
      | intro F2 hF =>
        have hpre : forall u, u ∈ F0 ++ F1 -> subB u H = false := by
          intro u hu
          cases mem_app u F0 F1 hu with
          | inl q => exact h0 u q
          | inr q =>
            cases hF.2.2.2.2 u q with
            | inl c1 => exact incons_notsub r u H hH hr c1
            | inr c2 =>
              cases consB_false P (diffP u r) (hG1 _ c2) with
              | intro a ha =>
                cases ha.2 with
                | intro b hb => exact notsub_of u H hH a b (mem_diffP r a u ha.1).1 (hP b hb.1) hb.2
        refine Exists.intro F1 (Exists.intro t0 (Exists.intro F2 (And.intro hF.1 (And.intro hF.2.1
          (And.intro hF.2.2.1 (And.intro hF.2.2.2.1 (And.intro hpre (fun ht => ?_))))))))
        rw [hF.1, app_assoc' F0 F1 (t0 :: F2)]
        exact firstSub_eq H t0 ht F2 (F0 ++ F1) hpre

end Found.Pnp148

#print axioms Found.Pnp148.notsub_of
#print axioms Found.Pnp148.incons_notsub
#print axioms Found.Pnp148.mat_of_matchedB
#print axioms Found.Pnp148.matched_notsub
#print axioms Found.Pnp148.app_assoc'
#print axioms Found.Pnp148.rmap_split
#print axioms Found.Pnp148.ct_seg
#print axioms Found.Pnp148.first_seg
