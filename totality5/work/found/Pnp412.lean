/-
  T330 piece 412. found/Pnp412 -- one layer of the depth induction for bounded-depth circuits
  (route W: fifty-fourth piece).

  A layered circuit f with t + 1 levels (Pnp384.Lay) on n = k + s + d variables, whose leaf terms
  are consistent and of width at most w, with (lvD f).length * (8 w (k + s))^s < d^s, has a
  restriction vector v of length n with k + s stars (Pnp377.good_layer) such that the circuit
  G v f = renC (posL (freesK 0 v)) (col (sw (get v) f)) (switch, collapse, rename the stars to
  0 .. k + s - 1) has t levels (lay_step, lay_ren), consistent leaf terms of width below s on the
  variables below k + s (step_narrow, sw_ok, step_in, dist_map, posL_inj), no more leaves than f
  (lv_step, lv_ren), and at every b the value of f at extV v b (eval_ren, ev_col, ev_sw).
    * G, LP;
    * mem_renCL, lay_ren, lv_ren, lvL_ren, dist_map, layer.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp395
import found.Pnp377

namespace Found.Pnp412

open Found.Pnp337 (Term DNF)
open Found.Pnp339 (vs)
open Found.Pnp350 (Cst)
open Found.Pnp365 (get)
open Found.Pnp366 (stars)
open Found.Pnp369 (vk_sound mem_map_inv)
open Found.Pnp115 (Pw mem_cons_cases)
open Found.Pnp123 (Dist)
open Found.Pnp383 (LC evC sw col ev_sw ev_col)
open Found.Pnp384 (Lay lay_step)
open Found.Pnp385 (lvD lvDL Narrow step_narrow)
open Found.Pnp387 (AllT FreeD sw_ok col_allT dist_cst)
open Found.Pnp389 (renT renD renC renCL ren_allT vs_ren len_ren)
open Found.Pnp391 (InS step_in)
open Found.Pnp393 (freesK posL extV freesK_len freesK_mem posL_lt posL_inj cons_ext eval_ren)
open Found.Pnp395 (len_app lay_ne lv_step)
open Found.Pnp377 (good_layer)

/-- Switch with the restriction of v, collapse, rename the stars of v to 0, 1, ... -/
def G (v : List (Option Bool)) (f : LC) : LC := renC (posL (freesK 0 v)) (col (sw (get v) f))

/-- The leaf-term property handed to the next layer. -/
def LP (m s : Nat) (u : Term) : Prop := Cst u /\ InS (fun x => x < m) u /\ u.length < s

theorem mem_renCL (sigma : Nat -> Nat) : forall (l : List LC) (x : LC), x ∈ renCL sigma l ->
    Exists fun y => y ∈ l /\ x = renC sigma y
  | [], _, h => nomatch h
  | f :: l, x, h => by
    cases mem_cons_cases h with
    | inl e => exact ⟨f, List.Mem.head _, e⟩
    | inr h' =>
      have ⟨y, hy, e⟩ := mem_renCL sigma l x h'
      exact ⟨y, List.Mem.tail _ hy, e⟩

/-- Renaming keeps the layered shape. -/
theorem lay_ren (sigma : Nat -> Nat) (t : Nat) : forall (b : Bool) (f : LC), Lay t b f -> Lay t b (renC sigma f) := by
  induction t with
  | zero =>
    intro b f h
    cases b with
    | true =>
      have ⟨D, e⟩ := h
      subst e
      exact ⟨renD sigma D, rfl⟩
    | false =>
      have ⟨C, e⟩ := h
      subst e
      exact ⟨renD sigma C, rfl⟩
  | succ t ih =>
    intro b f h
    cases b with
    | true =>
      have ⟨g, l, e, hl⟩ := h
      subst e
      refine ⟨renC sigma g, renCL sigma l, rfl, fun x hx => ?_⟩
      have ⟨y, hy, ey⟩ := mem_renCL sigma (g :: l) x hx
      rw [ey]
      exact ih false y (hl y hy)
    | false =>
      have ⟨g, l, e, hl⟩ := h
      subst e
      refine ⟨renC sigma g, renCL sigma l, rfl, fun x hx => ?_⟩
      have ⟨y, hy, ey⟩ := mem_renCL sigma (g :: l) x hx
      rw [ey]
      exact ih true y (hl y hy)

mutual
/-- Renaming keeps the number of leaves. -/
theorem lv_ren (sigma : Nat -> Nat) : forall f : LC, (lvD (renC sigma f)).length = (lvD f).length
  | .dnf _ => rfl
  | .cnf _ => rfl
  | .orL l => lvL_ren sigma l
  | .andL l => lvL_ren sigma l
theorem lvL_ren (sigma : Nat -> Nat) : forall l : List LC, (lvDL (renCL sigma l)).length = (lvDL l).length
  | [] => rfl
  | f :: l => by
    show (lvD (renC sigma f) ++ lvDL (renCL sigma l)).length = (lvD f ++ lvDL l).length
    rw [len_app, len_app, lv_ren sigma f, lvL_ren sigma l]
end

/-- A map that is one-to-one on the members keeps a list of distinct numbers distinct. -/
theorem dist_map (sigma : Nat -> Nat) : forall l : List Nat, Dist l ->
    (forall u u', u ∈ l -> u' ∈ l -> sigma u = sigma u' -> u = u') -> Dist (l.map sigma)
  | [], _, _ => True.intro
  | a :: l, hd, hi => by
    refine And.intro (fun b hb e => ?_) (dist_map sigma l hd.2 (fun u u' hu hu' => hi u u' (List.Mem.tail _ hu) (List.Mem.tail _ hu')))
    have ⟨c, hc, ec⟩ := mem_map_inv sigma l b hb
    rw [ec] at e
    exact hd.1 c hc (hi a c (List.Mem.head _) (List.Mem.tail _ hc) e)

/-- One layer: restrict, switch, collapse and rename; one level less, narrow leaves on k + s
  variables, no more leaves, and the same value. -/
theorem layer (f : LC) (t : Nat) (bb : Bool) (k s d w : Nat) (hl : Lay (t + 1) bb f)
    (hP : AllT (fun u => Cst u /\ InS (fun x => x < k + s + d) u /\ u.length <= w) f)
    (hsmall : (lvD f).length * (8 * w * (k + s)) ^ s < d ^ s) :
    Exists fun v : List (Option Bool) => v.length = k + s + d /\ stars v = k + s /\
      Lay t bb (G v f) /\ AllT (LP (k + s) s) (G v f) /\ (lvD (G v f)).length <= (lvD f).length /\
      forall b, evC b (G v f) = evC (extV v b) f := by
  have ⟨v, hv, hvk, hgood⟩ := good_layer (lvD f) k s d w (fun D hD u hu => (hP D hD u hu).1)
    (fun D hD u hu x hx => (hP D hD u hu).2.1 x hx) (fun D hD u hu => (hP D hD u hu).2.2) hsmall
  have hst : stars v = k + s := (vk_sound _ _ v hvk).2
  have hnar : Narrow s (col (sw (get v) f)) := step_narrow (get v) s f hgood
  have hfree : AllT (FreeD (get v)) (col (sw (get v) f)) := col_allT _ (sw (get v) f) (sw_ok (get v) f)
  have hin : AllT (InS (fun x => x < k + s + d)) (col (sw (get v) f)) :=
    step_in (fun x => x < k + s + d) (get v) f (fun D hD u hu => (hP D hD u hu).2.1)
  have memF : forall D, D ∈ lvD (col (sw (get v) f)) -> forall u, u ∈ D -> forall x, x ∈ vs u ->
      x ∈ freesK 0 v := by
    intro D hD u hu x hx
    have h1 := freesK_mem 0 v x ((hfree D hD u hu).1 x hx) (by rw [hv]; exact hin D hD u hu x hx)
    rw [Nat.zero_add] at h1
    exact h1
  refine ⟨v, hv, hst, lay_ren _ t bb _ (lay_step (get v) t bb f hl), ?_, ?_, ?_⟩
  · refine ren_allT (LP (k + s) s) (posL (freesK 0 v)) _ (fun D hD u hu => ⟨?_, ?_, ?_⟩)
    · apply dist_cst
      rw [vs_ren]
      exact dist_map _ (vs u) (hfree D hD u hu).2
        (fun x x' hx hx' e => posL_inj (freesK 0 v) x x' (memF D hD u hu x hx) (memF D hD u hu x' hx') e)
    · intro y hy
      show y < k + s
      rw [vs_ren] at hy
      have ⟨x, hx, ey⟩ := mem_map_inv _ (vs u) y hy
      rw [ey, ← hst, ← freesK_len 0 v]
      exact posL_lt (freesK 0 v) x (memF D hD u hu x hx)
    · rw [len_ren]
      exact hnar D hD u hu
  · exact Nat.le_trans (Nat.le_of_eq (lv_ren _ _)) (lv_step (get v) f (lay_ne (t + 1) bb f hl))
  · intro b
    show evC b (renC (posL (freesK 0 v)) (col (sw (get v) f))) = _
    rw [eval_ren v b _ (fun D hD u hu => (hfree D hD u hu).1), ev_col, ev_sw _ _ (cons_ext v b)]

end Found.Pnp412

#print axioms Found.Pnp412.mem_renCL
#print axioms Found.Pnp412.lay_ren
#print axioms Found.Pnp412.lv_ren
#print axioms Found.Pnp412.lvL_ren
#print axioms Found.Pnp412.dist_map
#print axioms Found.Pnp412.layer
