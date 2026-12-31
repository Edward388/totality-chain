/-
  T179, Danos–Regnier soundness. found/DRSound — the proof structure of an
  MLL derivation (found/ProofNets) and its switching graphs:
  * vertices are numbered while the structure is built (one vertex per
    link conclusion); links ax (i, j), ⊗ (i, j ↦ k), ⅋ (i, j ↦ k);
  * a switching s chooses, for each ⅋-vertex k, one premise (s k = true:
    left); the switching graph has the edges of ax, both ⊗-edges and the
    chosen ⅋-edge;
  * Danos–Regnier soundness: for every derivation and every switching, the
    switching graph is connected and has exactly one edge fewer than
    vertices — the characterisation of finite trees.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.ProofNets

namespace Found

namespace DR

open PN

/-! ## lists of edges, membership, connectivity -/

abbrev E := List (Nat × Nat)

theorem mem_l {x : Nat × Nat} : {A : E} → (B : E) → x ∈ A → x ∈ A ++ B
  | _ :: _, _, .head _ => .head _
  | _ :: _, B, .tail _ m => .tail _ (mem_l B m)

theorem mem_r {x : Nat × Nat} : (A : E) → {B : E} → x ∈ B → x ∈ A ++ B
  | [], _, m => m
  | _ :: A, _, m => .tail _ (mem_r A m)

def len : E → Nat
  | [] => 0
  | _ :: l => len l + 1

theorem len_app : (A B : E) → len (A ++ B) = len A + len B
  | [], B => (Nat.zero_add _).symm
  | _ :: A, B => by
    show len (A ++ B) + 1 = len A + 1 + len B
    rw [len_app A B, Nat.add_right_comm]

/-- connectivity in the undirected graph with edge list G -/
inductive Conn (G : E) : Nat → Nat → Prop where
  | refl (x : Nat) : Conn G x x
  | step {x y z : Nat} : ((x, y) ∈ G ∨ (y, x) ∈ G) → Conn G y z → Conn G x z

theorem conn_trans {G : E} {x y z : Nat} (h1 : Conn G x y) (h2 : Conn G y z) : Conn G x z := by
  induction h1 with
  | refl => exact h2
  | step e _ ih => exact .step e (ih h2)

theorem conn_symm {G : E} {x y : Nat} (h : Conn G x y) : Conn G y x := by
  induction h with
  | refl => exact .refl _
  | step e _ ih => exact conn_trans ih (.step (e.elim Or.inr Or.inl) (.refl _))

theorem conn_mono {G H : E} (hs : ∀ e, e ∈ G → e ∈ H) {x y : Nat} (h : Conn G x y) : Conn H x y := by
  induction h with
  | refl => exact .refl _
  | step e _ ih => exact .step (e.elim (fun m => Or.inl (hs _ m)) (fun m => Or.inr (hs _ m))) ih

theorem conn_edge {G : E} {x y : Nat} (m : (x, y) ∈ G) : Conn G x y := .step (Or.inl m) (.refl _)

theorem conn_edge' {G : E} {x y : Nat} (m : (x, y) ∈ G) : Conn G y x := .step (Or.inr m) (.refl _)

/-! ## vertex tuples along a sequent -/

def Vs : List F → Type
  | [] => PUnit
  | _ :: l => Nat × Vs l

def join : (Γ : List F) → {Δ : List F} → Vs Γ → Vs Δ → Vs (Γ ++ Δ)
  | [], _, _, w => w
  | _ :: Γ, _, v, w => (v.1, join Γ v.2 w)

def split : (Γ : List F) → {Δ : List F} → Vs (Γ ++ Δ) → Vs Γ × Vs Δ
  | [], _, w => (PUnit.unit, w)
  | _ :: Γ, _, v => ((v.1, (split Γ v.2).1), (split Γ v.2).2)

def InR (lo hi v : Nat) : Prop := lo ≤ v ∧ v < hi

def AllIn (lo hi : Nat) : (Γ : List F) → Vs Γ → Prop
  | [], _ => True
  | _ :: l, v => InR lo hi v.1 ∧ AllIn lo hi l v.2

theorem allIn_join (lo hi : Nat) : (Γ : List F) → {Δ : List F} → (v : Vs Γ) → (w : Vs Δ) →
    AllIn lo hi Γ v → AllIn lo hi Δ w → AllIn lo hi (Γ ++ Δ) (join Γ v w)
  | [], _, _, _, _, hw => hw
  | _ :: Γ, _, v, w, hv, hw => ⟨hv.1, allIn_join lo hi Γ v.2 w hv.2 hw⟩

theorem allIn_split (lo hi : Nat) : (Γ : List F) → {Δ : List F} → (v : Vs (Γ ++ Δ)) →
    AllIn lo hi (Γ ++ Δ) v → AllIn lo hi Γ (split Γ v).1 ∧ AllIn lo hi Δ (split Γ v).2
  | [], _, _, h => ⟨trivial, h⟩
  | _ :: Γ, _, v, h => ⟨⟨h.1, (allIn_split lo hi Γ v.2 h.2).1⟩, (allIn_split lo hi Γ v.2 h.2).2⟩

theorem inR_widen {lo hi lo' hi' v : Nat} (h1 : lo' ≤ lo) (h2 : hi ≤ hi') (h : InR lo hi v) : InR lo' hi' v :=
  ⟨Nat.le_trans h1 h.1, Nat.lt_of_lt_of_le h.2 h2⟩

theorem allIn_widen {lo hi lo' hi' : Nat} (h1 : lo' ≤ lo) (h2 : hi ≤ hi') : (Γ : List F) → (v : Vs Γ) →
    AllIn lo hi Γ v → AllIn lo' hi' Γ v
  | [], _, _ => trivial
  | _ :: Γ, v, h => ⟨inR_widen h1 h2 h.1, allIn_widen h1 h2 Γ v.2 h.2⟩

/-! ## the proof structure and its switching graph -/

structure R (Γ : List F) where
  G : E
  vs : Vs Γ
  nx : Nat

/-- the switching graph of the proof structure of d, vertices numbered from o -/
def build (s : Nat → Bool) : {Γ : List F} → D Γ → Nat → R Γ
  | _, .ax _, o => ⟨[(o, o + 1)], (o, (o + 1, PUnit.unit)), o + 2⟩
  | _, @D.tensor Γ Δ a b d1 d2, o =>
    let r1 := build s d1 o
    let r2 := build s d2 r1.nx
    let p1 := split Γ (Δ := [a]) r1.vs
    let p2 := split Δ (Δ := [b]) r2.vs
    ⟨r1.G ++ (r2.G ++ [(p1.2.1, r2.nx), (p2.2.1, r2.nx)]),
     join (Γ ++ Δ) (Δ := [F.tensor a b]) (join Γ p1.1 p2.1) (r2.nx, PUnit.unit), r2.nx + 1⟩
  | _, @D.par Γ a b d, o =>
    let r := build s d o
    let p := split Γ (Δ := [a, b]) r.vs
    ⟨r.G ++ [(cond (s r.nx) p.2.1 p.2.2.1, r.nx)],
     join Γ (Δ := [F.par a b]) p.1 (r.nx, PUnit.unit), r.nx + 1⟩
  | _, @D.exch Γ Δ a b d, o =>
    let r := build s d o
    let q := split (Γ ++ [a, b]) (Δ := Δ) r.vs
    let p := split Γ (Δ := [a, b]) q.1
    ⟨r.G, join (Γ ++ [b, a]) (Δ := Δ) (join Γ (Δ := [b, a]) p.1 (p.2.2.1, (p.2.1, PUnit.unit))) q.2, r.nx⟩


/-- a switching graph is a tree: connected, vertices in [o, nx), one edge fewer than vertices -/
def Tree {Γ : List F} (o : Nat) (r : R Γ) : Prop :=
  o + (len r.G + 1) = r.nx ∧ AllIn o r.nx Γ r.vs ∧ ∀ v, InR o r.nx v → Conn r.G v o

theorem arith (o a : Nat) : (b : Nat) → o + (a + (b + 2) + 1) = o + (a + 1) + (b + 1) + 1
  | 0 => rfl
  | b + 1 => congrArg Nat.succ (arith o a b)

theorem le_of_cnt {o l n : Nat} (h : o + (l + 1) = n) : o ≤ n := h ▸ Nat.le_add_right o (l + 1)

/-- Danos–Regnier soundness: every switching graph of a derivation is a tree -/
theorem dr_sound (s : Nat → Bool) : {Γ : List F} → (d : D Γ) → (o : Nat) → Tree o (build s d o)
  | _, .ax _, o => by
    refine ⟨rfl, ⟨⟨Nat.le_refl o, Nat.lt_succ_of_le (Nat.le_succ o)⟩,
      ⟨Nat.le_succ o, Nat.lt_succ_self _⟩, trivial⟩, fun v hv => ?_⟩
    show Conn [(o, o + 1)] v o
    cases Nat.lt_or_ge v (o + 1) with
    | inl h =>
      have e : v = o := Nat.le_antisymm (Nat.le_of_lt_succ h) hv.1
      rw [e]; exact .refl _
    | inr h =>
      have e : v = o + 1 := Nat.le_antisymm (Nat.le_of_lt_succ hv.2) h
      rw [e]; exact conn_edge' (.head _)
  | _, @D.tensor Γ Δ a b d1 d2, o => by
    let r1 := build s d1 o
    let r2 := build s d2 r1.nx
    have t1 : Tree o r1 := dr_sound s d1 o
    have t2 : Tree r1.nx r2 := dr_sound s d2 r1.nx
    let p1 := split Γ (Δ := [a]) r1.vs
    let p2 := split Δ (Δ := [b]) r2.vs
    let k := r2.nx
    let G := r1.G ++ (r2.G ++ [(p1.2.1, k), (p2.2.1, k)])
    have h1 : o ≤ r1.nx := le_of_cnt t1.1
    have h2 : r1.nx ≤ k := le_of_cnt t2.1
    have hk : k ≤ k + 1 := Nat.le_succ k
    have s1 := allIn_split o r1.nx Γ r1.vs t1.2.1
    have s2 := allIn_split r1.nx k Δ r2.vs t2.2.1
    have c1 : ∀ v, Conn r1.G v o → Conn G v o := fun _ c => conn_mono (fun _ m => mem_l _ m) c
    have c2 : ∀ v w, Conn r2.G v w → Conn G v w := fun _ _ c =>
      conn_mono (fun _ m => mem_r r1.G (mem_l _ m)) c
    have ek : Conn G k o :=
      .step (Or.inr (mem_r r1.G (mem_r r2.G (.head _)))) (c1 _ (t1.2.2 _ s1.2.1))
    have e1 : Conn G r1.nx k :=
      conn_trans (c2 _ _ (conn_symm (t2.2.2 _ s2.2.1)))
        (conn_edge (mem_r r1.G (mem_r r2.G (.tail _ (.head _)))))
    refine ⟨?_, ?_, fun v hv => ?_⟩
    · show o + (len G + 1) = k + 1
      have e : len G = len r1.G + (len r2.G + 2) := by rw [len_app, len_app]; rfl
      rw [e, arith o (len r1.G) (len r2.G), t1.1, t2.1]
    · exact allIn_join o (k + 1) (Γ ++ Δ) _ _
        (allIn_join o (k + 1) Γ p1.1 p2.1 (allIn_widen (Nat.le_refl o) (Nat.le_trans h2 hk) Γ p1.1 s1.1)
          (allIn_widen h1 hk Δ p2.1 s2.1))
        ⟨⟨Nat.le_trans h1 h2, Nat.lt_succ_self k⟩, trivial⟩
    · show Conn G v o
      cases Nat.lt_or_ge v r1.nx with
      | inl h => exact c1 _ (t1.2.2 v ⟨hv.1, h⟩)
      | inr h =>
        cases Nat.lt_or_ge v k with
        | inl h' => exact conn_trans (c2 _ _ (t2.2.2 v ⟨h, h'⟩)) (conn_trans e1 ek)
        | inr h' =>
          have e : v = k := Nat.le_antisymm (Nat.le_of_lt_succ hv.2) h'
          rw [e]; exact ek
  | _, @D.par Γ a b d, o => by
    let r := build s d o
    have t : Tree o r := dr_sound s d o
    let p := split Γ (Δ := [a, b]) r.vs
    let k := r.nx
    let c := cond (s k) p.2.1 p.2.2.1
    let G := r.G ++ [(c, k)]
    have h1 : o ≤ k := le_of_cnt t.1
    have sp := allIn_split o k Γ r.vs t.2.1
    have hc : InR o k c := by
      show InR o k (cond (s k) p.2.1 p.2.2.1)
      cases s k with
      | true => exact sp.2.1
      | false => exact sp.2.2.1
    have ek : Conn G k o :=
      .step (Or.inr (mem_r r.G (.head _))) (conn_mono (fun _ m => mem_l _ m) (t.2.2 c hc))
    refine ⟨?_, ?_, fun v hv => ?_⟩
    · show o + (len G + 1) = k + 1
      have e : len G = len r.G + 1 := len_app _ _
      rw [e]
      exact congrArg Nat.succ t.1
    · exact allIn_join o (k + 1) Γ p.1 _ (allIn_widen (Nat.le_refl o) (Nat.le_succ k) Γ p.1 sp.1)
        ⟨⟨h1, Nat.lt_succ_self k⟩, trivial⟩
    · show Conn G v o
      cases Nat.lt_or_ge v k with
      | inl h => exact conn_mono (fun _ m => mem_l _ m) (t.2.2 v ⟨hv.1, h⟩)
      | inr h =>
        have e : v = k := Nat.le_antisymm (Nat.le_of_lt_succ hv.2) h
        rw [e]; exact ek
  | _, @D.exch Γ Δ a b d, o => by
    let r := build s d o
    have t : Tree o r := dr_sound s d o
    let q := split (Γ ++ [a, b]) (Δ := Δ) r.vs
    let p := split Γ (Δ := [a, b]) q.1
    have sq := allIn_split o r.nx (Γ ++ [a, b]) r.vs t.2.1
    have sp := allIn_split o r.nx Γ q.1 sq.1
    exact ⟨t.1, allIn_join o r.nx (Γ ++ [b, a]) _ q.2
      (allIn_join o r.nx Γ p.1 _ sp.1 ⟨sp.2.2.1, sp.2.1, trivial⟩) sq.2, t.2.2⟩

/-- every switching graph of every derivation is a tree -/
theorem danos_regnier_sound {Γ : List F} (d : D Γ) (s : Nat → Bool) :
    (∀ v, InR 0 (build s d 0).nx v → Conn (build s d 0).G v 0) ∧ len (build s d 0).G + 1 = (build s d 0).nx :=
  ⟨(dr_sound s d 0).2.2, (Nat.zero_add _).symm.trans (dr_sound s d 0).1⟩

end DR

end Found

#print axioms Found.DR.mem_l
#print axioms Found.DR.mem_r
#print axioms Found.DR.len_app
#print axioms Found.DR.conn_trans
#print axioms Found.DR.conn_symm
#print axioms Found.DR.conn_mono
#print axioms Found.DR.allIn_join
#print axioms Found.DR.allIn_split
#print axioms Found.DR.allIn_widen
#print axioms Found.DR.arith
#print axioms Found.DR.dr_sound
#print axioms Found.DR.danos_regnier_sound
#print axioms Found.DR.conn_edge
#print axioms Found.DR.conn_edge'
#print axioms Found.DR.inR_widen
#print axioms Found.DR.le_of_cnt
