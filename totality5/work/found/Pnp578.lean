/-
  T330 piece 578. found/Pnp578 -- root-to-leaf paths of the IMP-style tree are sequences of long
  rounds (route W, algorithmic side: the encoding side of Pnp572.seqQ).

  A root-to-leaf path of a grafted tree splits into a root-to-leaf path of the base tree and a
  root-to-leaf path of the grafted continuation (graft_split_leaf). So every root-to-leaf path of
  procQ k D cont f rho is: some rounds on D, each answering the variables of the longest canonical
  branch (a block chain over D, Pnp577.round_chain) with more than k variables, followed by a path
  of cont (procQ_path); and every root-to-leaf path of seqQ is a sequence of rounds over the DNFs
  of the list, each with more than k variables, whose answers make up the path (seqQ_path).
    * LongL, PathR; ble_false', graft_split_leaf, procQ_path, seqQ_path.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp577

namespace Found.Pnp578

open Found.Pnp327 (upd)
open Found.Pnp337 (DNF)
open Found.Pnp339 (DT ct)
open Found.Pnp341 (Follows)
open Found.Pnp343 (Good)
open Found.Pnp344 (updL)
open Found.Pnp345 (follows_leaf)
open Found.Pnp350 (Cst)
open Found.Pnp362 (pis)
open Found.Pnp422 (ht)
open Found.Pnp423 (graft)
open Found.Pnp571 (lpath lpath_len)
open Found.Pnp572 (full procQ seqQ full_path)
open Found.Pnp573 (lpath_full_good)
open Found.Pnp577 (Round ChainQ betas round_chain)

/-- Every round answers more than k variables. -/
def LongL (k : Nat) : List Round -> Prop
  | [] => True
  | (_, bs, _) :: rs => k < (pis bs).length /\ LongL k rs

/-- Every root-to-leaf path of T from rho is a sequence of long rounds over L. -/
def PathR (L : List DNF) (k : Nat) (T : DT) (rho : Nat -> Option Bool) : Prop :=
  forall (p : List (Nat × Bool)) (c : Bool), Follows p T (.leaf c) ->
    Exists fun rs : List Round => ChainQ L rho rs /\ betas rs = p /\ LongL k rs

theorem ble_false' : forall a b : Nat, Nat.ble a b = false -> b < a
  | 0, _, h => Bool.noConfusion h
  | _ + 1, 0, _ => Nat.succ_le_succ (Nat.zero_le _)
  | a + 1, b + 1, h => Nat.succ_le_succ (ble_false' a b h)

/-- A root-to-leaf path of a grafted tree passes a leaf of the base tree. -/
theorem graft_split_leaf (g : (Nat -> Option Bool) -> DT) (c : Bool) :
    forall (T : DT) (rho : Nat -> Option Bool) (p : List (Nat × Bool)), Good rho T ->
      Follows p (graft g T rho) (.leaf c) ->
      Exists fun p1 : List (Nat × Bool) => Exists fun p2 : List (Nat × Bool) => Exists fun c' : Bool =>
        p = p1 ++ p2 /\ Follows p1 T (.leaf c') /\ Follows p2 (g (updL rho p1)) (.leaf c)
  | .leaf c', _, p, _, hf => ⟨[], p, c', rfl, rfl, hf⟩
  | .node v l t, rho, p, hg, hf => by
    have hv : rho v = none := (hg [(v, false)] l ⟨rfl, rfl⟩).1
    have gr : graft g (.node v l t) rho = .node v (graft g l (upd rho v false)) (graft g t (upd rho v true)) := by
      show (match rho v with
        | some true => graft g t rho
        | some false => graft g l rho
        | none => DT.node v (graft g l (upd rho v false)) (graft g t (upd rho v true))) = _
      rw [hv]
    rw [gr] at hf
    cases p with
    | nil => exact nomatch hf
    | cons y p' =>
      obtain ⟨w, b⟩ := y
      obtain ⟨ew, hf'⟩ := hf
      cases b with
      | true =>
        have hg' : Good (upd rho v true) t := fun q T2 hq => (hg ((v, true) :: q) T2 ⟨rfl, hq⟩).2
        obtain ⟨p1, p2, c', ep, h1, h2⟩ := graft_split_leaf g c t (upd rho v true) p' hg' hf'
        refine ⟨(w, true) :: p1, p2, c', by rw [ep]; rfl, ⟨ew, h1⟩, ?_⟩
        rw [ew]
        exact h2
      | false =>
        have hg' : Good (upd rho v false) l := fun q T2 hq => (hg ((v, false) :: q) T2 ⟨rfl, hq⟩).2
        obtain ⟨p1, p2, c', ep, h1, h2⟩ := graft_split_leaf g c l (upd rho v false) p' hg' hf'
        refine ⟨(w, false) :: p1, p2, c', by rw [ep]; rfl, ⟨ew, h1⟩, ?_⟩
        rw [ew]
        exact h2

theorem procQ_path (L : List DNF) (k : Nat) (D : DNF) (hD : D ∈ L) (hcs : forall t, t ∈ D -> Cst t)
    (cont : (Nat -> Option Bool) -> DT) (hc : forall sigma, PathR L k (cont sigma) sigma) :
    forall (f : Nat) (rho : Nat -> Option Bool), PathR L k (procQ k D cont f rho) rho
  | 0, rho => hc rho
  | f + 1, rho => by
    intro p c hf
    have hf0 : Follows p (Found.Pnp551.stepK (Nat.ble (ht (ct D rho)) k) (cont rho)
        (graft (fun r => procQ k D cont f r) (full (Found.Pnp364.fsts (lpath (ct D rho)))) rho)) (.leaf c) := hf
    cases hb : Nat.ble (ht (ct D rho)) k with
    | true =>
      rw [hb] at hf0
      exact hc rho p c hf0
    | false =>
      rw [hb] at hf0
      have hf1 : Follows p (graft (fun r => procQ k D cont f r) (full (Found.Pnp364.fsts (lpath (ct D rho)))) rho)
          (.leaf c) := hf0
      obtain ⟨p1, p2, c', ep, h1, h2⟩ := graft_split_leaf (fun r => procQ k D cont f r) c _ rho p
        (lpath_full_good D rho) hf1
      obtain ⟨rs, hq, hbe, hl⟩ := procQ_path L k D hD hcs cont hc f (updL rho p1) p2 c h2
      obtain ⟨bs, hch, hpis, _, _, _, _⟩ := round_chain D hcs rho
      have hfs : Found.Pnp364.fsts p1 = Found.Pnp364.fsts (pis bs) := by
        rw [hpis]
        exact full_path _ p1 c' h1
      have hlong : k < (pis bs).length := by
        rw [hpis, lpath_len]
        exact ble_false' _ _ hb
      refine ⟨(D, bs, p1) :: rs, ⟨hD, hch, hfs, hq⟩, ?_, ⟨hlong, hl⟩⟩
      show p1 ++ betas rs = p
      rw [hbe, ep]

theorem seqQ_path (L : List DNF) (h : (Nat -> Option Bool) -> DT) (hh : forall sigma, Exists fun c => h sigma = .leaf c)
    (k fuel : Nat) (hcs : forall D, D ∈ L -> forall t, t ∈ D -> Cst t) :
    forall (Ds : List DNF), (forall D, D ∈ Ds -> D ∈ L) ->
      forall rho : Nat -> Option Bool, PathR L k (seqQ h k fuel Ds rho) rho
  | [], _, rho => by
    intro p c hf
    obtain ⟨c0, hc0⟩ := hh rho
    have hf' : Follows p (.leaf c0) (.leaf c) := by rw [<- hc0]; exact hf
    have hp : p = [] := follows_leaf c0 p _ hf'
    exact ⟨[], True.intro, hp.symm, True.intro⟩
  | D :: Ds, hsub, rho =>
    procQ_path L k D (hsub D (List.Mem.head Ds)) (hcs D (hsub D (List.Mem.head Ds)))
      (fun r => seqQ h k fuel Ds r)
      (fun sigma => seqQ_path L h hh k fuel hcs Ds (fun D' hD' => hsub D' (List.Mem.tail D hD')) sigma) fuel rho

end Found.Pnp578

#print axioms Found.Pnp578.ble_false'
#print axioms Found.Pnp578.graft_split_leaf
#print axioms Found.Pnp578.procQ_path
#print axioms Found.Pnp578.seqQ_path
