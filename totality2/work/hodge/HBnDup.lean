/-
  hodge/HBnDup.lean — HODGE cell HB-n, statement check of step HB-n.1 (hodge/HBnStmt5.Pseudo2). IsComplex lets the
  list T.K hold a simplex twice, and appending a second copy of a simplex keeps every clause of IsTriangS (each clause
  quantifies over members of T.K, and the onto clause only needs some member). facetCount counts list entries, so the
  copy raises the count at every face of that simplex: Pseudo2 fails on every shell triangulation in which some
  (2n - 1)-simplex lies in a 2n-simplex, which every triangulation of X with n >= 1 has. The step is restated with
  distinct simplices as Pseudo2R (exactly two distinct 2n-simplices contain each (2n - 1)-simplex).
    mem_app1, mem_app_l   membership in l ++ [y]
    filter_cons2, filter_app, len_app   hand list lemmas
    dup_triang     appending a copy of a member of T.K keeps IsTriangS
    count_dup      facetCount grows by one when the appended copy is counted
    pseudo2_dup    Pseudo2 contradicts any face f in T.K counted at some top simplex s0 of T.K
    CoFace, Pseudo2R   the restated step
  Lean 4 core plus hodge/HBnStmt5. Proofs by hand.
-/
import hodge.HBnStmt5

namespace HBnDup
open Open.HodgeF LibRat Open.RQ HBnStmt5

theorem mem_app1 {α : Type} {x : α} : ∀ {l : List α} {y : α}, x ∈ l ++ [y] → x ∈ l ∨ x = y
  | [], _, h => by
    have h2 : x ∈ [_] := h
    cases h2 with
    | head => exact Or.inr rfl
    | tail _ h' => exact nomatch h'
  | a :: l, y, h => by
    have h2 : x ∈ a :: (l ++ [y]) := h
    cases h2 with
    | head => exact Or.inl (List.Mem.head _)
    | tail _ h' =>
      match mem_app1 h' with
      | Or.inl m => exact Or.inl (List.Mem.tail _ m)
      | Or.inr e => exact Or.inr e

theorem mem_app_l {α : Type} {x y : α} : ∀ {l : List α}, x ∈ l → x ∈ l ++ [y]
  | _ :: _, List.Mem.head _ => List.Mem.head _
  | _ :: _, List.Mem.tail _ h => List.Mem.tail _ (mem_app_l h)

theorem filter_cons2 {α : Type} (p : α → Bool) (x : α) (l : List α) :
    List.filter p (x :: l) = cond (p x) (x :: List.filter p l) (List.filter p l) := by
  show (match p x with | true => x :: List.filter p l | false => List.filter p l) = _
  cases p x <;> rfl

theorem filter_app {α : Type} (p : α → Bool) : ∀ (a b : List α), (a ++ b).filter p = a.filter p ++ b.filter p
  | [], _ => rfl
  | x :: a, b => by
    show List.filter p (x :: (a ++ b)) = List.filter p (x :: a) ++ List.filter p b
    rw [filter_cons2, filter_cons2, filter_app p a b]
    cases p x <;> rfl

theorem len_app {α : Type} : ∀ l1 l2 : List α, (l1 ++ l2).length = l1.length + l2.length
  | [], l2 => (Nat.zero_add l2.length).symm
  | _ :: l1, l2 => by
    show (l1 ++ l2).length + 1 = (l1.length + 1) + l2.length
    rw [len_app l1 l2, Nat.add_assoc, Nat.add_comm l2.length 1, ← Nat.add_assoc]

/-- **Appending a copy of a member of T.K keeps IsTriangS.** -/
theorem dup_triang (N : Nat) (eqs : List CPoly) (T : Triang) (s0 : Simp) (hs0 : s0 ∈ T.K)
    (hT : IsTriangS N eqs T) : IsTriangS N eqs ⟨T.K ++ [s0], T.V, T.sig⟩ := by
  obtain ⟨⟨⟨c1, c2⟩, hv, hsg, hf, hon, hinj⟩, hsh⟩ := hT
  have bk : ∀ s, s ∈ T.K ++ [s0] → s ∈ T.K := fun s h => match mem_app1 h with
    | Or.inl m => m
    | Or.inr e => by rw [e]; exact hs0
  refine ⟨⟨⟨fun s h => c1 s (bk s h), fun s h i hi h2 => mem_app_l (c2 s (bk s h) i hi h2)⟩,
    fun s h => hv s (bk s h), fun s h => hsg s (bk s h), fun s h => hf s (bk s h), fun z hz e he => ?_,
    fun e he => ?_⟩, fun s h => hsh s (bk s h)⟩
  · obtain ⟨s, t, hs, ht, ha⟩ := hon z hz e he
    exact ⟨s, t, mem_app_l hs, ht, ha⟩
  · obtain ⟨δ, hδ, hd⟩ := hinj e he
    exact ⟨δ, hδ, fun s s' t t' hs hs' => hd s s' t t' (bk s hs) (bk s' hs')⟩

/-- **facetCount grows by one when the appended copy is counted.** -/
theorem count_dup (K : List Simp) (d : Nat) (f s0 : Simp)
    (hp : (s0.length == d + 1 && f.all (fun v => s0.contains v)) = true) :
    facetCount (K ++ [s0]) d f = facetCount K d f + 1 := by
  unfold facetCount
  rw [filter_app, len_app, filter_cons2, hp]
  rfl

/-- **Pseudo2 fails at any face f of T.K counted at some top simplex s0 of T.K.** -/
theorem pseudo2_dup (hP : Pseudo2) (N n : Nat) (eqs : List CPoly) (hX : SmoothProj N n eqs) (T : Triang)
    (hT : IsTriangS N eqs T) (f : Simp) (hf : f ∈ T.K) (hl : f.length = 2 * n) (s0 : Simp) (hs0 : s0 ∈ T.K)
    (hp : (s0.length == 2 * n + 1 && f.all (fun v => s0.contains v)) = true) : False := by
  have c1 := hP N n eqs hX T hT f hf hl
  have c2 := hP N n eqs hX ⟨T.K ++ [s0], T.V, T.sig⟩ (dup_triang N eqs T s0 hs0 hT) f (mem_app_l hf) hl
  have e : facetCount (T.K ++ [s0]) (2 * n) f = facetCount T.K (2 * n) f + 1 := count_dup T.K (2 * n) f s0 hp
  rw [c1] at e
  rw [e] at c2
  exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj c2))

/-- s is a d-simplex containing every vertex of f. -/
def CoFace (d : Nat) (f s : Simp) : Prop := s.length = d + 1 ∧ ∀ v, v ∈ f → v ∈ s

/-- Step HB-n.1, restated: every (2n - 1)-simplex of a shell triangulation of a smooth projective X of complex
dimension n lies in exactly two distinct 2n-simplices. -/
def Pseudo2R : Prop :=
  ∀ (N n : Nat) (eqs : List CPoly), SmoothProj N n eqs → ∀ T : Triang, IsTriangS N eqs T →
    ∀ f, f ∈ T.K → f.length = 2 * n →
      ∃ s1 s2, s1 ≠ s2 ∧ s1 ∈ T.K ∧ s2 ∈ T.K ∧ CoFace (2 * n) f s1 ∧ CoFace (2 * n) f s2 ∧
        ∀ s, s ∈ T.K → CoFace (2 * n) f s → s = s1 ∨ s = s2

end HBnDup

#print axioms HBnDup.mem_app1
#print axioms HBnDup.mem_app_l
#print axioms HBnDup.filter_cons2
#print axioms HBnDup.filter_app
#print axioms HBnDup.len_app
#print axioms HBnDup.dup_triang
#print axioms HBnDup.count_dup
#print axioms HBnDup.pseudo2_dup
#print axioms HBnDup.CoFace
#print axioms HBnDup.Pseudo2R
