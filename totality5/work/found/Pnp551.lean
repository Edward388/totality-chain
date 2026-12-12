/-
  T330 piece 551. found/Pnp551 -- the adaptive partial decision tree of a sequence of DNFs
  (route W, algorithmic side: regions as leaves of a partial tree, as in Impagliazzo, Matthews
  and Paturi).

  seqK h k Ds rho walks through D_1, ..., D_m: if the canonical tree of D_i under the current
  restriction has height at most k it is skipped, otherwise the whole canonical tree is grafted in
  and the walk goes on at each of its leaves. The leaves are partial cubes (no side constraints).
  Every path is NF (seqK_good), and on each leaf region every D_i is computed by some decision
  tree of height at most k (Small, SmallL): skipped DNFs by their canonical tree, grafted ones by
  a constant leaf. So if h sigma computes P wherever all D_i are small, the partial tree computes
  P (seqK_eval).
    * stepK, seqK, Small, SmallL;
    * ble_le, small_mono, cons0, small_of_det, seqK_good, seqK_eval.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp437

namespace Found.Pnp551

open Found.Pnp329 (Cons ext)
open Found.Pnp335 (Ext)
open Found.Pnp337 (DNF evalDNF)
open Found.Pnp339 (DT evalDT ct ct_eval)
open Found.Pnp343 (Good ct_good)
open Found.Pnp344 (updL)
open Found.Pnp422 (ht)
open Found.Pnp423 (graft ext_trans)
open Found.Pnp426 (Det cons_of_ext graft_path det_mono ct_det)
open Found.Pnp431 (graft_split)
open Found.Pnp437 (nf_join leaf_good)

theorem ble_le : forall a b : Nat, Nat.ble a b = true -> a <= b
  | 0, _, _ => Nat.zero_le _
  | _ + 1, 0, h => Bool.noConfusion h
  | a + 1, b + 1, h => Nat.succ_le_succ (ble_le a b h)

def stepK (c : Bool) (A B : DT) : DT :=
  match c with
  | true => A
  | false => B

/-- The adaptive partial tree: graft in the canonical tree of D only when it is taller than k. -/
def seqK (h : (Nat -> Option Bool) -> DT) (k : Nat) : List DNF -> (Nat -> Option Bool) -> DT
  | [], rho => h rho
  | D :: Ds, rho => stepK (Nat.ble (ht (ct D rho)) k) (seqK h k Ds rho) (graft (seqK h k Ds) (ct D rho) rho)

/-- D is computed on the region of sigma by a tree of height at most k. -/
def Small (k : Nat) (D : DNF) (sigma : Nat -> Option Bool) : Prop :=
  Exists fun T : DT => ht T <= k /\ forall a, Cons a sigma -> evalDNF a D = evalDT a T

def SmallL (k : Nat) : List DNF -> (Nat -> Option Bool) -> Prop
  | [], _ => True
  | D :: Ds, sigma => Small k D sigma /\ SmallL k Ds sigma

theorem small_mono (k : Nat) (D : DNF) (s u : Nat -> Option Bool) (he : Ext s u) (h : Small k D s) : Small k D u :=
  match h with
  | ⟨T, h1, h2⟩ => ⟨T, h1, fun a ha => h2 a (cons_of_ext a s u he ha)⟩

theorem cons0 (sigma : Nat -> Option Bool) : Cons (ext sigma) sigma := by
  intro w b hw
  show (match sigma w with
    | some b => b
    | none => false) = b
  rw [hw]

theorem small_of_det (k : Nat) (D : DNF) (sigma : Nat -> Option Bool) (h : Det D sigma) : Small k D sigma :=
  ⟨.leaf (evalDNF (ext sigma) D), Nat.zero_le k, fun a ha => h a (ext sigma) ha (cons0 sigma)⟩

theorem short_small (k : Nat) (D : DNF) (rho : Nat -> Option Bool) (hb : Nat.ble (ht (ct D rho)) k = true) :
    Small k D rho :=
  ⟨ct D rho, ble_le _ _ hb, fun a ha => (ct_eval a D rho ha).symm⟩

/-- Every path of the adaptive partial tree is NF. -/
theorem seqK_good (h : (Nat -> Option Bool) -> DT) (hh : forall sigma, Exists fun c => h sigma = .leaf c) (k : Nat) :
    forall (Ds : List DNF) (rho : Nat -> Option Bool), Good rho (seqK h k Ds rho)
  | [], rho => by
    obtain ⟨c, hc⟩ := hh rho
    show Good rho (h rho)
    rw [hc]; exact leaf_good rho c
  | D :: Ds, rho => by
    show Good rho (stepK (Nat.ble (ht (ct D rho)) k) (seqK h k Ds rho) (graft (seqK h k Ds) (ct D rho) rho))
    cases Nat.ble (ht (ct D rho)) k with
    | true => exact seqK_good h hh k Ds rho
    | false =>
      intro p T' hf
      cases graft_split (seqK h k Ds) (ct D rho) rho p T' (ct_good D rho) hf with
      | inl h1 =>
        obtain ⟨T'', hT⟩ := h1
        exact ct_good D rho p T'' hT
      | inr h2 =>
        obtain ⟨p1, p2, c, ep, h1, h3⟩ := h2
        rw [ep]
        exact nf_join p1 p2 rho (ct_good D rho p1 (.leaf c) h1) (seqK_good h hh k Ds (updL rho p1) p2 T' h3)

/-- The partial tree computes P when h does wherever every D_i is small. -/
theorem seqK_eval (P : (Nat -> Bool) -> Bool) (h : (Nat -> Option Bool) -> DT) (k : Nat) :
    forall (Ds : List DNF) (rho : Nat -> Option Bool),
      (forall sigma, Ext rho sigma -> SmallL k Ds sigma -> forall a, Cons a sigma -> evalDT a (h sigma) = P a) ->
      forall a, Cons a rho -> evalDT a (seqK h k Ds rho) = P a
  | [], rho, H, a, hc => H rho (fun _ _ x => x) True.intro a hc
  | D :: Ds, rho, H, a, hc => by
    show evalDT a (stepK (Nat.ble (ht (ct D rho)) k) (seqK h k Ds rho) (graft (seqK h k Ds) (ct D rho) rho)) = P a
    cases hb : Nat.ble (ht (ct D rho)) k with
    | true =>
      exact seqK_eval P h k Ds rho
        (fun u hu hs b hbb => H u hu ⟨small_mono k D rho u hu (short_small k D rho hb), hs⟩ b hbb) a hc
    | false =>
      have ⟨s, h1, h2, h3, h4⟩ := graft_path (seqK h k Ds) a (ct D rho) rho hc
      show evalDT a (graft (seqK h k Ds) (ct D rho) rho) = P a
      rw [h3]
      refine seqK_eval P h k Ds s (fun u hu hs b hbb => H u (ext_trans _ _ _ h1 hu) ⟨?_, hs⟩ b hbb) a h2
      exact small_of_det k D u (det_mono D s u hu (ct_det D rho s a h1 h4))

end Found.Pnp551

#print axioms Found.Pnp551.ble_le
#print axioms Found.Pnp551.small_mono
#print axioms Found.Pnp551.cons0
#print axioms Found.Pnp551.small_of_det
#print axioms Found.Pnp551.short_small
#print axioms Found.Pnp551.seqK_good
#print axioms Found.Pnp551.seqK_eval
