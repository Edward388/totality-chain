/-
  T330 piece 431. found/Pnp431 -- a path of the canonical tree of a sequence gives block chains
  over the sequence (route W, algorithmic side: fifth counting piece of the extended switching
  lemma).

  A path of a grafted tree whose base tree queries only free variables either stays in the base
  tree, or reaches one of its leaves and continues in the tree grafted there (graft_split). For the
  canonical tree of a sequence D_1, ..., D_m (Pnp426.seqT) ending in leaves, a path therefore runs
  through complete paths of the canonical trees of D_1, D_2, ... (to a leaf: covering chains,
  Pnp430.chain_of_blkC) and ends inside one of them (Pnp370.chain_of_blk3). So it gives block chains
  over the sequence (Pnp428.ChainS) whose answers are the path (seq_chain), the input of the
  decoder decS.
    * chain_L, graft_split, seq_chain.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp430

namespace Found.Pnp431

open Found.Pnp327 (upd)
open Found.Pnp337 (DNF)
open Found.Pnp339 (DT ct)
open Found.Pnp341 (Follows)
open Found.Pnp343 (NF Good ct_good)
open Found.Pnp344 (updL)
open Found.Pnp345 (follows_leaf)
open Found.Pnp350 (Cst)
open Found.Pnp356 (ct_blocksF)
open Found.Pnp362 (Blocks Chain pis)
open Found.Pnp363 (ChainL)
open Found.Pnp364 (app_nil')
open Found.Pnp370 (chain_of_blk3)
open Found.Pnp423 (graft)
open Found.Pnp426 (seqT)
open Found.Pnp428 (ChainS pisS)
open Found.Pnp429 (ct_blocksC)
open Found.Pnp430 (chain_of_blkC)

theorem chain_L : forall (bs : Blocks) (D : DNF) (a : Nat -> Option Bool), Chain D a bs -> ChainL D a bs
  | [], _, _, _ => True.intro
  | (t, S, pi) :: bs, D, a, hc => by
    obtain ⟨D1, D2, hD, hD1, hct, hf, hB, hpiB, hBpi, hcv, hrest⟩ := hc
    exact ⟨D1, D2, hD, hD1, hct, hf, hB, hpiB, hBpi, Or.inl hcv, chain_L bs D2 (updL a pi) hrest⟩

/-- A path of a grafted tree stays in the base tree or passes one of its leaves. -/
theorem graft_split (g : (Nat -> Option Bool) -> DT) :
    forall (T : DT) (rho : Nat -> Option Bool) (p : List (Nat × Bool)) (T' : DT), Good rho T ->
      Follows p (graft g T rho) T' ->
      (Exists fun T'' => Follows p T T'') \/
      (Exists fun p1 : List (Nat × Bool) => Exists fun p2 : List (Nat × Bool) => Exists fun c : Bool =>
        p = p1 ++ p2 /\ Follows p1 T (.leaf c) /\ Follows p2 (g (updL rho p1)) T')
  | .leaf c, _, p, _, _, hf => Or.inr ⟨[], p, c, rfl, rfl, hf⟩
  | .node v l t, rho, p, T', hg, hf => by
    have hv : rho v = none := (hg [(v, false)] l ⟨rfl, rfl⟩).1
    have gr : graft g (.node v l t) rho = .node v (graft g l (upd rho v false)) (graft g t (upd rho v true)) := by
      show (match rho v with
        | some true => graft g t rho
        | some false => graft g l rho
        | none => DT.node v (graft g l (upd rho v false)) (graft g t (upd rho v true))) = _
      rw [hv]
    rw [gr] at hf
    cases p with
    | nil => exact Or.inl ⟨.node v l t, rfl⟩
    | cons y p' =>
      obtain ⟨w, b⟩ := y
      obtain ⟨ew, hf'⟩ := hf
      cases b with
      | true =>
        have hg' : Good (upd rho v true) t := fun q T2 hq => (hg ((v, true) :: q) T2 ⟨rfl, hq⟩).2
        cases graft_split g t (upd rho v true) p' T' hg' hf' with
        | inl h =>
          obtain ⟨T'', h1⟩ := h
          exact Or.inl ⟨T'', ew, h1⟩
        | inr h =>
          obtain ⟨p1, p2, c, ep, h1, h2⟩ := h
          refine Or.inr ⟨(w, true) :: p1, p2, c, by rw [ep]; rfl, ⟨ew, h1⟩, ?_⟩
          rw [ew]
          exact h2
      | false =>
        have hg' : Good (upd rho v false) l := fun q T2 hq => (hg ((v, false) :: q) T2 ⟨rfl, hq⟩).2
        cases graft_split g l (upd rho v false) p' T' hg' hf' with
        | inl h =>
          obtain ⟨T'', h1⟩ := h
          exact Or.inl ⟨T'', ew, h1⟩
        | inr h =>
          obtain ⟨p1, p2, c, ep, h1, h2⟩ := h
          refine Or.inr ⟨(w, false) :: p1, p2, c, by rw [ep]; rfl, ⟨ew, h1⟩, ?_⟩
          rw [ew]
          exact h2

/-- A path of the canonical tree of a sequence, ending in leaves, gives block chains over it. -/
theorem seq_chain (h : (Nat -> Option Bool) -> DT) (hh : forall sigma, Exists fun c => h sigma = .leaf c) :
    forall (Ds : List DNF) (rho : Nat -> Option Bool) (p : List (Nat × Bool)) (T' : DT),
      (forall D, D ∈ Ds -> forall t, t ∈ D -> Cst t) -> Follows p (seqT h Ds rho) T' ->
      Exists fun bss : List Blocks => ChainS Ds rho bss /\ pisS bss = p
  | [], rho, p, T', _, hf => by
    obtain ⟨c, hc⟩ := hh rho
    have hf' : Follows p (.leaf c) T' := by rw [<- hc]; exact hf
    have hp : p = [] := follows_leaf c p T' hf'
    exact ⟨[], True.intro, hp.symm⟩
  | D :: Ds, rho, p, T', hcs, hf => by
    have hcD : forall t, t ∈ D -> Cst t := hcs D (List.Mem.head Ds)
    have hcs' : forall D', D' ∈ Ds -> forall t, t ∈ D' -> Cst t := fun D' hD => hcs D' (List.Mem.tail D hD)
    cases graft_split (seqT h Ds) (ct D rho) rho p T' (ct_good D rho) hf with
    | inl h1 =>
      obtain ⟨T'', hT⟩ := h1
      obtain ⟨bs, hc, hp, _⟩ :=
        chain_of_blk3 D rho p hcD (ct_blocksF D rho p T'' hT) (ct_good D rho p T'' hT)
      refine ⟨[bs], hc, ?_⟩
      show pis bs ++ [] = p
      rw [app_nil', hp]
    | inr h2 =>
      obtain ⟨p1, p2, c, ep, h1, h3⟩ := h2
      obtain ⟨bs, hc, hp, _⟩ :=
        chain_of_blkC D rho p1 hcD (ct_blocksC c D rho p1 h1) (ct_good D rho p1 (.leaf c) h1)
      obtain ⟨bss, hcs2, hp2⟩ := seq_chain h hh Ds (updL rho p1) p2 T' hcs' h3
      cases bss with
      | nil =>
        refine ⟨[bs], chain_L bs D rho hc, ?_⟩
        show pis bs ++ [] = p
        have hp2' : p2 = [] := hp2.symm
        rw [app_nil', hp, ep, hp2', app_nil']
      | cons b2 bss' =>
        refine ⟨bs :: b2 :: bss', ⟨hc, ?_⟩, ?_⟩
        · rw [hp]; exact hcs2
        · show pis bs ++ pisS (b2 :: bss') = p
          rw [hp, hp2, ep]

end Found.Pnp431

#print axioms Found.Pnp431.chain_L
#print axioms Found.Pnp431.graft_split
#print axioms Found.Pnp431.seq_chain
