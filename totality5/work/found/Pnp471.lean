/-
  T330 piece 471. found/Pnp471 -- star sets and the restrictions with a given star set (route W,
  algorithmic side: Impagliazzo, Matthews and Paturi 2012, Lemma 3.3 with a fixed star set U).

  UM l d lists the masks with l marks (stars) and d unmarks (fixed places). fill u bs is the
  restriction vector with stars at the marks of u and the bits bs, in order, at the other places;
  pat reads the marks back (pat_fill) and unf the bits (unf_fill, when there are as many bits as
  unmarks, nf u). Masks of UM l d have d unmarks (um_nf) and are listed without repetition
  (um_dist), and filling one with d bits gives a vector of VK (l + d) l (fill_vk).
    * UM, fill, pat, unf, nf;
    * pat_fill, unf_fill, um_nf0, um_nfS, um_nf, cons_inj, um_dist0, um_distS, um_dist, fill_vk0, fill_vkS, fill_vk.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp448
import found.Pnp385
import found.Pnp369
import found.Pnp362

namespace Found.Pnp471

open Found.Pnp369 (VK mem_map_inv)
open Found.Pnp362 (mem_app_l mem_app_r mem_app_inv)
open Found.Pnp385 (mem_map')
open Found.Pnp448 (DistL dist_map dist_app)

/-- Masks with l marks and d unmarks. -/
def UM0 : Nat -> List (List Bool)
  | 0 => [[]]
  | d + 1 => (UM0 d).map (List.cons false)

def UMs (prev : Nat -> List (List Bool)) : Nat -> List (List Bool)
  | 0 => (prev 0).map (List.cons true)
  | d + 1 => (prev (d + 1)).map (List.cons true) ++ (UMs prev d).map (List.cons false)

/-- Masks with l stars (true) and d fixed places (false). -/
def UM : Nat -> Nat -> List (List Bool)
  | 0, d => UM0 d
  | l + 1, d => UMs (UM l) d

/-- Stars at the marks, the bits at the other places. -/
def fill : List Bool -> List Bool -> List (Option Bool)
  | [], _ => []
  | true :: u, bs => none :: fill u bs
  | false :: u, [] => some false :: fill u []
  | false :: u, b :: bs => some b :: fill u bs

def pat : List (Option Bool) -> List Bool
  | [] => []
  | none :: v => true :: pat v
  | some _ :: v => false :: pat v

def unf : List (Option Bool) -> List Bool
  | [] => []
  | none :: v => unf v
  | some b :: v => b :: unf v

def nf : List Bool -> Nat
  | [] => 0
  | true :: u => nf u
  | false :: u => nf u + 1

theorem pat_fill : forall (u bs : List Bool), pat (fill u bs) = u
  | [], _ => rfl
  | true :: u, bs => congrArg (List.cons true) (pat_fill u bs)
  | false :: u, [] => congrArg (List.cons false) (pat_fill u [])
  | false :: u, _ :: bs => congrArg (List.cons false) (pat_fill u bs)

theorem unf_fill : forall (u bs : List Bool), bs.length = nf u -> unf (fill u bs) = bs
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | true :: u, bs, h => unf_fill u bs h
  | false :: _, [], h => by cases h
  | false :: u, b :: bs, h => congrArg (List.cons b) (unf_fill u bs (Nat.succ.inj h))

theorem um_nf0 : forall (d : Nat) (u : List Bool), u ∈ UM 0 d -> nf u = d
  | 0, u, h => by
    have h0 : u ∈ ([[]] : List (List Bool)) := h
    cases h0 with
    | head => rfl
    | tail _ h' => cases h'
  | d + 1, u, h => by
    obtain ⟨x, hx, e⟩ := mem_map_inv _ _ u h
    rw [e]
    exact congrArg (fun z => z + 1) (um_nf0 d x hx)

theorem um_nfS (l : Nat) (ih : forall (d : Nat) (u : List Bool), u ∈ UM l d -> nf u = d) :
    forall (d : Nat) (u : List Bool), u ∈ UM (l + 1) d -> nf u = d
  | 0, u, h => by
    obtain ⟨x, hx, e⟩ := mem_map_inv _ _ u h
    rw [e]
    exact ih 0 x hx
  | d + 1, u, h => by
    cases mem_app_inv _ _ h with
    | inl h1 =>
      obtain ⟨x, hx, e⟩ := mem_map_inv _ _ u h1
      rw [e]
      exact ih (d + 1) x hx
    | inr h2 =>
      obtain ⟨x, hx, e⟩ := mem_map_inv _ _ u h2
      rw [e]
      exact congrArg (fun z => z + 1) (um_nfS l ih d x hx)

theorem um_nf : forall (l d : Nat) (u : List Bool), u ∈ UM l d -> nf u = d
  | 0 => um_nf0
  | l + 1 => um_nfS l (um_nf l)

theorem cons_inj (b : Bool) (x y : List Bool) (h : b :: x = b :: y) : x = y := List.cons.inj h |>.2

theorem um_dist0 : forall d : Nat, DistL (UM 0 d)
  | 0 => show DistL ([[]] : List (List Bool)) from And.intro (fun _ h _ => nomatch h) True.intro
  | d + 1 => dist_map _ _ (fun x y _ _ e => cons_inj false x y e) (um_dist0 d)

theorem um_distS (l : Nat) (ih : forall d : Nat, DistL (UM l d)) : forall d : Nat, DistL (UM (l + 1) d)
  | 0 => dist_map _ _ (fun x y _ _ e => cons_inj true x y e) (ih 0)
  | d + 1 =>
    dist_app _ _ (dist_map _ _ (fun x y _ _ e => cons_inj true x y e) (ih (d + 1)))
      (dist_map _ _ (fun x y _ _ e => cons_inj false x y e) (um_distS l ih d))
      (fun a b ha hb e => by
        obtain ⟨x, _, ex⟩ := mem_map_inv _ _ a ha
        obtain ⟨y, _, ey⟩ := mem_map_inv _ _ b hb
        rw [ex, ey] at e
        cases e)

theorem um_dist : forall l d : Nat, DistL (UM l d)
  | 0 => um_dist0
  | l + 1 => um_distS l (um_dist l)

/-- Filling a mask of UM 0 d with d bits gives a vector with no stars. -/
theorem fill_vk0 : forall (d : Nat) (u bs : List Bool), u ∈ UM 0 d -> bs.length = d -> fill u bs ∈ VK (0 + d) 0
  | 0, u, bs, h, hb => by
    have h0 : u ∈ ([[]] : List (List Bool)) := h
    cases h0 with
    | head =>
      cases bs with
      | nil => exact List.Mem.head _
      | cons _ _ => cases hb
    | tail _ h' => cases h'
  | d + 1, u, bs, h, hb => by
    obtain ⟨x, hx, e⟩ := mem_map_inv _ _ u h
    rw [e]
    cases bs with
    | nil => cases hb
    | cons b bs =>
      have hb' : bs.length = d := Nat.succ.inj hb
      show some b :: fill x bs ∈ (VK (0 + d) 0).map (List.cons (some false)) ++ (VK (0 + d) 0).map (List.cons (some true))
      cases b with
      | false => exact mem_app_l _ _ (mem_map' _ _ _ (fill_vk0 d x bs hx hb'))
      | true => exact mem_app_r _ _ (mem_map' _ _ _ (fill_vk0 d x bs hx hb'))

theorem fill_vkS (l : Nat)
    (ih : forall (d : Nat) (u bs : List Bool), u ∈ UM l d -> bs.length = d -> fill u bs ∈ VK (l + d) l) :
    forall (d : Nat) (u bs : List Bool), u ∈ UM (l + 1) d -> bs.length = d -> fill u bs ∈ VK (l + 1 + d) (l + 1)
  | 0, u, bs, h, hb => by
    obtain ⟨x, hx, e⟩ := mem_map_inv _ _ u h
    rw [e]
    show none :: fill x bs ∈ (VK (l + 0) l).map (List.cons none) ++
      ((VK (l + 0) (l + 1)).map (List.cons (some false)) ++ (VK (l + 0) (l + 1)).map (List.cons (some true)))
    exact mem_app_l _ _ (mem_map' _ _ _ (ih 0 x bs hx hb))
  | d + 1, u, bs, h, hb => by
    cases mem_app_inv _ _ h with
    | inl h1 =>
      obtain ⟨x, hx, e⟩ := mem_map_inv _ _ u h1
      rw [e]
      have r := ih (d + 1) x bs hx hb
      have ea : l + 1 + (d + 1) = (l + (d + 1)) + 1 := Nat.add_right_comm l 1 (d + 1)
      rw [ea]
      show none :: fill x bs ∈ (VK (l + (d + 1)) l).map (List.cons none) ++
        ((VK (l + (d + 1)) (l + 1)).map (List.cons (some false)) ++ (VK (l + (d + 1)) (l + 1)).map (List.cons (some true)))
      exact mem_app_l _ _ (mem_map' _ _ _ r)
    | inr h2 =>
      obtain ⟨x, hx, e⟩ := mem_map_inv _ _ u h2
      rw [e]
      cases bs with
      | nil => cases hb
      | cons b bs =>
        have hb' : bs.length = d := Nat.succ.inj hb
        have r := fill_vkS l ih d x bs hx hb'
        show some b :: fill x bs ∈ (VK (l + 1 + d) l).map (List.cons none) ++
          ((VK (l + 1 + d) (l + 1)).map (List.cons (some false)) ++ (VK (l + 1 + d) (l + 1)).map (List.cons (some true)))
        cases b with
        | false => exact mem_app_r _ _ (mem_app_l _ _ (mem_map' _ _ _ r))
        | true => exact mem_app_r _ _ (mem_app_r _ _ (mem_map' _ _ _ r))

/-- Filling a mask of UM l d with d bits gives a vector with l stars among l + d places. -/
theorem fill_vk : forall (l d : Nat) (u bs : List Bool), u ∈ UM l d -> bs.length = d -> fill u bs ∈ VK (l + d) l
  | 0 => fill_vk0
  | l + 1 => fill_vkS l (fill_vk l)

end Found.Pnp471

#print axioms Found.Pnp471.pat_fill
#print axioms Found.Pnp471.unf_fill
#print axioms Found.Pnp471.um_nf0
#print axioms Found.Pnp471.um_nfS
#print axioms Found.Pnp471.um_nf
#print axioms Found.Pnp471.cons_inj
#print axioms Found.Pnp471.um_dist0
#print axioms Found.Pnp471.um_distS
#print axioms Found.Pnp471.um_dist
#print axioms Found.Pnp471.fill_vk0
#print axioms Found.Pnp471.fill_vkS
#print axioms Found.Pnp471.fill_vk
