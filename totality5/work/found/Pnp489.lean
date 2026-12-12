/-
  T330 piece 489. found/Pnp489 -- the variables of the region CNF are free (route W, algorithmic
  side: Impagliazzo, Matthews and Paturi 2012, Section 3: the region constraints live on the stars
  of the restriction, so they can be renamed with the next-level circuit).

  The variables of a path of a good tree are free under the restriction (nf_free, full_free), and so
  are the variables of the long-path terms (longA_free). For a listed region (p, m) of regs k Ds rho,
  the variables of p (regs_path_free), of the negated long-path CNFs (rcF_free) and so of the whole
  region CNF rcAll (rc_free) are free under rho.
    * nf_free, full_free, longA_free, litC_vars, regs_path_free, rcF_free, rc_free.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp488
import found.Pnp327
import found.Pnp337
import found.Pnp339
import found.Pnp342
import found.Pnp343
import found.Pnp344
import found.Pnp362
import found.Pnp369
import found.Pnp373
import found.Pnp387
import found.Pnp444
import found.Pnp446
import found.Pnp465
import found.Pnp486

namespace Found.Pnp489

open Found.RootComp (CNF Clause)
open Found.Pnp327 (upd)
open Found.Pnp337 (Term DNF negT negD)
open Found.Pnp339 (DT vs ct)
open Found.Pnp342 (sub_upd)
open Found.Pnp343 (NF Good ct_good)
open Found.Pnp344 (updL)
open Found.Pnp362 (mem_app_inv)
open Found.Pnp369 (mem_map_inv)
open Found.Pnp373 (mem_filtB)
open Found.Pnp387 (vs_negT good_node)
open Found.Pnp444 (longA longT)
open Found.Pnp446 (fullP regs mem_bindL fullP_follows)
open Found.Pnp465 (updL_none)
open Found.Pnp486 (cut cut_full)
open Found.Pnp488 (litC rcF rcAll)

theorem nf_free : forall (rho : Nat -> Option Bool) (q : List (Nat × Bool)), NF rho q ->
    forall x, x ∈ q -> rho x.1 = none
  | _, [], _, _, hx => nomatch hx
  | rho, (v, b) :: q, h, x, hx => by
    cases Found.Pnp115.mem_cons_cases hx with
    | inl e => rw [e]; exact h.1
    | inr hx' => exact sub_upd rho v b x.1 (nf_free (upd rho v b) q h.2 x hx')

theorem full_free (D : DNF) (rho : Nat -> Option Bool) (q : List (Nat × Bool)) (hq : q ∈ fullP (ct D rho)) :
    forall x, x ∈ q -> rho x.1 = none := by
  obtain ⟨c, hf⟩ := fullP_follows (ct D rho) q hq
  exact nf_free rho q (ct_good D rho q (.leaf c) hf)

theorem longA_free : forall (T : DT) (k : Nat) (rho : Nat -> Option Bool), Good rho T ->
    forall t, t ∈ longA T k -> forall u, u ∈ vs t -> rho u = none
  | .leaf _, _, _, _, _, ht, _, _ => nomatch ht
  | .node _ _ _, 0, _, _, t, ht, u, hu => by
    cases Found.Pnp115.mem_cons_cases ht with
    | inl e => rw [e] at hu; exact nomatch (hu : u ∈ ([] : List Nat))
    | inr h' => exact nomatch h'
  | .node v l r, k + 1, rho, h, t, ht, u, hu => by
    have ⟨h0, hl, hr⟩ := good_node rho v l r h
    have key : forall (b : Bool) (T : DT),
        (forall t', t' ∈ longA T k -> forall u, u ∈ vs t' -> upd rho v b u = none) ->
        t ∈ (longA T k).map (List.cons (b, v)) -> rho u = none := by
      intro b T ih ht'
      obtain ⟨t', m, e⟩ := mem_map_inv (List.cons (b, v)) (longA T k) t ht'
      rw [e] at hu
      cases Found.Pnp115.mem_cons_cases hu with
      | inl eu => rw [eu]; exact h0
      | inr hu' => exact sub_upd rho v b u (ih t' m u hu')
    cases mem_app_inv _ _ ht with
    | inl h1 => exact key false l (longA_free l k (upd rho v false) hl) h1
    | inr h2 => exact key true r (longA_free r k (upd rho v true) hr) h2

theorem litC_vars : forall (p : List (Nat × Bool)) (c : Clause), c ∈ litC p ->
    forall u, u ∈ vs c -> Exists fun x => x ∈ p /\ u = x.1
  | [], _, h, _, _ => nomatch h
  | (w, b) :: p, c, h, u, hu => by
    cases Found.Pnp115.mem_cons_cases h with
    | inl e =>
      rw [e] at hu
      cases Found.Pnp115.mem_cons_cases hu with
      | inl eu => exact ⟨(w, b), List.Mem.head p, eu⟩
      | inr hu' => exact nomatch hu'
    | inr h' =>
      obtain ⟨x, hx, ex⟩ := litC_vars p c h' u hu
      exact ⟨x, List.Mem.tail _ hx, ex⟩

theorem regs_path_free (k : Nat) : forall (Ds : List DNF) (rho : Nat -> Option Bool)
    (pm : List (Nat × Bool) × List Bool), pm ∈ regs k Ds rho -> forall x, x ∈ pm.1 -> rho x.1 = none
  | [], _, pm, h, x, hx => by
    cases Found.Pnp115.mem_cons_cases h with
    | inl e => rw [e] at hx; exact nomatch hx
    | inr h' => exact nomatch h'
  | D :: Ds, rho, pm, h, x, hx => by
    cases mem_app_inv _ _ h with
    | inl h1 =>
      obtain ⟨pm', hm', e⟩ := mem_map_inv _ _ pm h1
      rw [e] at hx
      exact regs_path_free k Ds rho pm' hm' x hx
    | inr h1 =>
      obtain ⟨q, hq, hx2⟩ := mem_bindL _ pm _ h1
      obtain ⟨pm', hm', e⟩ := mem_map_inv _ _ pm hx2
      rw [e] at hx
      cases mem_app_inv _ _ hx with
      | inl hq' => exact full_free D rho q (mem_filtB _ _ q hq).1 x hq'
      | inr hp' => exact updL_none q rho x.1 (regs_path_free k Ds (updL rho q) pm' hm' x hp')

theorem rcF_free (k : Nat) : forall (Ds : List DNF) (rho : Nat -> Option Bool)
    (pm : List (Nat × Bool) × List Bool), pm ∈ regs k Ds rho ->
    forall c, c ∈ rcF k Ds rho pm.1 pm.2 -> forall u, u ∈ vs c -> rho u = none
  | [], _, pm, h, c, hc, _, _ => by
    cases Found.Pnp115.mem_cons_cases h with
    | inl e => rw [e] at hc; exact nomatch hc
    | inr h' => exact nomatch h'
  | D :: Ds, rho, pm, h, c, hc, u, hu => by
    cases mem_app_inv _ _ h with
    | inl h1 =>
      obtain ⟨pm', hm', e⟩ := mem_map_inv _ _ pm h1
      rw [e] at hc
      have hc' : c ∈ negD (longT k (ct D rho)) ++ rcF k Ds rho pm'.1 pm'.2 := hc
      cases mem_app_inv _ _ hc' with
      | inl hn =>
        obtain ⟨t, ht, et⟩ := mem_map_inv negT _ c hn
        rw [et, vs_negT] at hu
        exact longA_free (ct D rho) k rho (ct_good D rho) t ht u hu
      | inr hr => exact rcF_free k Ds rho pm' hm' c hr u hu
    | inr h1 =>
      obtain ⟨q, hq, hx2⟩ := mem_bindL _ pm _ h1
      obtain ⟨pm', hm', e⟩ := mem_map_inv _ _ pm hx2
      rw [e] at hc
      have hcut : cut (ct D rho) (q ++ pm'.1) = (q, pm'.1) := cut_full _ q pm'.1 (mem_filtB _ _ q hq).1
      have er : rcF k (D :: Ds) rho (q ++ pm'.1) (true :: pm'.2) = rcF k Ds (updL rho q) pm'.1 pm'.2 := by
        show rcF k Ds (updL rho (cut (ct D rho) (q ++ pm'.1)).1) (cut (ct D rho) (q ++ pm'.1)).2 pm'.2 = _
        rw [hcut]
      have hc' : c ∈ rcF k (D :: Ds) rho (q ++ pm'.1) (true :: pm'.2) := hc
      rw [er] at hc'
      exact updL_none q rho u (rcF_free k Ds (updL rho q) pm' hm' c hc' u hu)

/-- Every variable of the region CNF is free under rho. -/
theorem rc_free (k : Nat) (Ds : List DNF) (rho : Nat -> Option Bool) (pm : List (Nat × Bool) × List Bool)
    (h : pm ∈ regs k Ds rho) : forall c, c ∈ rcAll k Ds rho pm.1 pm.2 -> forall u, u ∈ vs c -> rho u = none := by
  intro c hc u hu
  have hc' : c ∈ litC pm.1 ++ rcF k Ds rho pm.1 pm.2 := hc
  cases mem_app_inv _ _ hc' with
  | inl hl =>
    obtain ⟨x, hx, ex⟩ := litC_vars pm.1 c hl u hu
    rw [ex]
    exact regs_path_free k Ds rho pm h x hx
  | inr hr => exact rcF_free k Ds rho pm h c hr u hu

end Found.Pnp489

#print axioms Found.Pnp489.nf_free
#print axioms Found.Pnp489.full_free
#print axioms Found.Pnp489.longA_free
#print axioms Found.Pnp489.litC_vars
#print axioms Found.Pnp489.regs_path_free
#print axioms Found.Pnp489.rcF_free
#print axioms Found.Pnp489.rc_free
