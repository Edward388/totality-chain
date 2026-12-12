/-
  T330 piece 492. found/Pnp492 -- the variables of the region CNF are variables of the DNFs (route
  W, algorithmic side: Impagliazzo, Matthews and Paturi 2012, Section 3; the region constraints stay
  on the variables of the circuit, so after renaming they stay below the number of stars).

  If every term of every DNF of Ds has its variables in S, then so do the paths of the canonical
  trees (full_in, longA_in), the paths of the listed regions (regs_path_in), the negated long-path
  CNFs (rcF_in) and the whole region CNF rcAll (rc_in).
    * full_in, longA_in, regs_path_in, rcF_in, rc_in.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp489
import found.Pnp337
import found.Pnp339
import found.Pnp344
import found.Pnp362
import found.Pnp369
import found.Pnp373
import found.Pnp387
import found.Pnp391
import found.Pnp444
import found.Pnp446
import found.Pnp486
import found.Pnp488

namespace Found.Pnp492

open Found.RootComp (CNF Clause)
open Found.Pnp337 (Term DNF negT negD)
open Found.Pnp339 (DT vs ct)
open Found.Pnp344 (updL)
open Found.Pnp362 (mem_app_inv)
open Found.Pnp369 (mem_map_inv)
open Found.Pnp373 (mem_filtB)
open Found.Pnp387 (vs_negT)
open Found.Pnp391 (PathV ct_in pnode)
open Found.Pnp444 (longA longT)
open Found.Pnp446 (fullP regs mem_bindL fullP_follows)
open Found.Pnp486 (cut cut_full)
open Found.Pnp488 (litC rcF rcAll)
open Found.Pnp489 (litC_vars)

theorem full_in (S : Nat -> Prop) (T : DT) (hT : PathV S T) (q : List (Nat × Bool)) (hq : q ∈ fullP T) :
    forall x, x ∈ q -> S x.1 := by
  obtain ⟨c, hf⟩ := fullP_follows T q hq
  exact hT q (.leaf c) hf

theorem longA_in (S : Nat -> Prop) : forall (T : DT) (k : Nat), PathV S T ->
    forall t, t ∈ longA T k -> forall u, u ∈ vs t -> S u
  | .leaf _, _, _, _, ht, _, _ => nomatch ht
  | .node _ _ _, 0, _, t, ht, u, hu => by
    cases Found.Pnp115.mem_cons_cases ht with
    | inl e => rw [e] at hu; exact nomatch (hu : u ∈ ([] : List Nat))
    | inr h' => exact nomatch h'
  | .node v l r, k + 1, h, t, ht, u, hu => by
    have ⟨h0, hl, hr⟩ := pnode S v l r h
    have key : forall (b : Bool) (T : DT), PathV S T ->
        t ∈ (longA T k).map (List.cons (b, v)) -> S u := by
      intro b T hT ht'
      obtain ⟨t', m, e⟩ := mem_map_inv (List.cons (b, v)) (longA T k) t ht'
      rw [e] at hu
      cases Found.Pnp115.mem_cons_cases hu with
      | inl eu => rw [eu]; exact h0
      | inr hu' => exact longA_in S T k hT t' m u hu'
    cases mem_app_inv _ _ ht with
    | inl h1 => exact key false l hl h1
    | inr h2 => exact key true r hr h2

theorem regs_path_in (S : Nat -> Prop) (k : Nat) : forall (Ds : List DNF),
    (forall D, D ∈ Ds -> forall t, t ∈ D -> forall u, u ∈ vs t -> S u) ->
    forall (rho : Nat -> Option Bool) (pm : List (Nat × Bool) × List Bool), pm ∈ regs k Ds rho ->
    forall x, x ∈ pm.1 -> S x.1
  | [], _, _, pm, h, x, hx => by
    cases Found.Pnp115.mem_cons_cases h with
    | inl e => rw [e] at hx; exact nomatch hx
    | inr h' => exact nomatch h'
  | D :: Ds, hD, rho, pm, h, x, hx => by
    have hD' : forall D', D' ∈ Ds -> forall t, t ∈ D' -> forall u, u ∈ vs t -> S u :=
      fun D' h' => hD D' (List.Mem.tail D h')
    cases mem_app_inv _ _ h with
    | inl h1 =>
      obtain ⟨pm', hm', e⟩ := mem_map_inv _ _ pm h1
      rw [e] at hx
      exact regs_path_in S k Ds hD' rho pm' hm' x hx
    | inr h1 =>
      obtain ⟨q, hq, hx2⟩ := mem_bindL _ pm _ h1
      obtain ⟨pm', hm', e⟩ := mem_map_inv _ _ pm hx2
      rw [e] at hx
      cases mem_app_inv _ _ hx with
      | inl hq' =>
        exact full_in S (ct D rho) (ct_in S D (hD D (List.Mem.head Ds)) rho) q (mem_filtB _ _ q hq).1 x hq'
      | inr hp' => exact regs_path_in S k Ds hD' (updL rho q) pm' hm' x hp'

theorem rcF_in (S : Nat -> Prop) (k : Nat) : forall (Ds : List DNF),
    (forall D, D ∈ Ds -> forall t, t ∈ D -> forall u, u ∈ vs t -> S u) ->
    forall (rho : Nat -> Option Bool) (pm : List (Nat × Bool) × List Bool), pm ∈ regs k Ds rho ->
    forall c, c ∈ rcF k Ds rho pm.1 pm.2 -> forall u, u ∈ vs c -> S u
  | [], _, _, pm, h, c, hc, _, _ => by
    cases Found.Pnp115.mem_cons_cases h with
    | inl e => rw [e] at hc; exact nomatch hc
    | inr h' => exact nomatch h'
  | D :: Ds, hD, rho, pm, h, c, hc, u, hu => by
    have hD' : forall D', D' ∈ Ds -> forall t, t ∈ D' -> forall u, u ∈ vs t -> S u :=
      fun D' h' => hD D' (List.Mem.tail D h')
    cases mem_app_inv _ _ h with
    | inl h1 =>
      obtain ⟨pm', hm', e⟩ := mem_map_inv _ _ pm h1
      rw [e] at hc
      have hc' : c ∈ negD (longT k (ct D rho)) ++ rcF k Ds rho pm'.1 pm'.2 := hc
      cases mem_app_inv _ _ hc' with
      | inl hn =>
        obtain ⟨t, ht, et⟩ := mem_map_inv negT _ c hn
        rw [et, vs_negT] at hu
        exact longA_in S (ct D rho) k (ct_in S D (hD D (List.Mem.head Ds)) rho) t ht u hu
      | inr hr => exact rcF_in S k Ds hD' rho pm' hm' c hr u hu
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
      exact rcF_in S k Ds hD' (updL rho q) pm' hm' c hc' u hu

/-- Every variable of the region CNF is a variable of the DNFs. -/
theorem rc_in (S : Nat -> Prop) (k : Nat) (Ds : List DNF)
    (hD : forall D, D ∈ Ds -> forall t, t ∈ D -> forall u, u ∈ vs t -> S u)
    (rho : Nat -> Option Bool) (pm : List (Nat × Bool) × List Bool) (h : pm ∈ regs k Ds rho) :
    forall c, c ∈ rcAll k Ds rho pm.1 pm.2 -> forall u, u ∈ vs c -> S u := by
  intro c hc u hu
  have hc' : c ∈ litC pm.1 ++ rcF k Ds rho pm.1 pm.2 := hc
  cases mem_app_inv _ _ hc' with
  | inl hl =>
    obtain ⟨x, hx, ex⟩ := litC_vars pm.1 c hl u hu
    rw [ex]
    exact regs_path_in S k Ds hD rho pm h x hx
  | inr hr => exact rcF_in S k Ds hD rho pm h c hr u hu

end Found.Pnp492

#print axioms Found.Pnp492.full_in
#print axioms Found.Pnp492.longA_in
#print axioms Found.Pnp492.regs_path_in
#print axioms Found.Pnp492.rcF_in
#print axioms Found.Pnp492.rc_in
