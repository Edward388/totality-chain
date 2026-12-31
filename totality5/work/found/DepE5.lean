/-
  Line dependence logic ↔ ESO, part 5. found/DepE5 — quantifier blocks in
  team semantics (classical point):
  * a prefix of ∀/∃ over a team whose tuples satisfy the prefix (in the
    Tarski sense, QP) yields teams of tuples satisfying the matrix
    (prefix_intro), and conversely a team satisfying the prefix gives a
    team of extended tuples from which the prefix holds of every tuple
    of the original team (prefix_elim);
  * a block of k universal quantifiers duplicates the team over all
    k-tuples (allN_ok); a block of k existential quantifiers is the same as
    one function choosing k values (exN_intro, exN_elim).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.DepE4

namespace Found

namespace DE

open CP

variable {D : Type} (d0 : D) (I : Nat → List D → Prop)

def prefixD : List Bool → DF → DF
  | [], χ => χ
  | true :: p, χ => .all (prefixD p χ)
  | false :: p, χ => .ex (prefixD p χ)

theorem prefix_intro (K : Classical') (χ : DF) (P : List D → Prop) : (p : List Bool) → (T : Team D) → (d : Nat) →
    (∀ T' : Team D, (∀ v, T' v → P v ∧ len v = d + lenB p) → TS d0 I T' χ) →
    (∀ u, T u → QP p u P ∧ len u = d) → TS d0 I T (prefixD p χ)
  | [], T, d, hχ, hT => hχ T (fun v hv => ⟨(hT v hv).1, (hT v hv).2⟩)
  | true :: p, T, d, hχ, hT => prefix_intro K χ P p _ (d + 1)
      (fun T' h => hχ T' (fun v hv => ⟨(h v hv).1, by rw [(h v hv).2]; show d + 1 + lenB p = d + (lenB p + 1); rw [Nat.add_right_comm, Nat.add_assoc]⟩))
      (fun _ ⟨u, a, hu, e⟩ => by rw [e]; exact ⟨(hT u hu).1 a, by rw [len_snoc', (hT u hu).2]⟩)
  | false :: p, T, d, hχ, hT =>
    let F : List D → D := fun u => K.ch (fun a => (∃ b, QP p (u ++ [b]) P) → QP p (u ++ [a]) P)
      ((K.lem (∃ b, QP p (u ++ [b]) P)).elim (fun ⟨b, hb⟩ => ⟨b, fun _ => hb⟩) (fun hn => ⟨d0, fun h => absurd h hn⟩))
    ⟨F, prefix_intro K χ P p _ (d + 1)
      (fun T' h => hχ T' (fun v hv => ⟨(h v hv).1, by rw [(h v hv).2]; show d + 1 + lenB p = d + (lenB p + 1); rw [Nat.add_right_comm, Nat.add_assoc]⟩))
      (fun _ ⟨u, hu, e⟩ => by
        rw [e]
        exact ⟨K.ch_spec (fun a => (∃ b, QP p (u ++ [b]) P) → QP p (u ++ [a]) P) _ (hT u hu).1,
          by rw [len_snoc', (hT u hu).2]⟩)⟩

theorem prefix_elim (χ : DF) : (p : List Bool) → (T : Team D) → (d : Nat) → TS d0 I T (prefixD p χ) →
    (∀ u, T u → len u = d) →
    ∃ T' : Team D, TS d0 I T' χ ∧ (∀ v, T' v → len v = d + lenB p) ∧
      ∀ P : List D → Prop, (∀ v, T' v → P v) → ∀ u, T u → QP p u P
  | [], T, d, h, hl => ⟨T, h, hl, fun _ hP u hu => hP u hu⟩
  | true :: p, T, d, h, hl =>
    match prefix_elim χ p _ (d + 1) h (fun _ ⟨u, a, hu, e⟩ => by rw [e, len_snoc', hl u hu]) with
    | ⟨T', h1, h2, h3⟩ => ⟨T', h1, fun v hv => by rw [h2 v hv]; show d + 1 + lenB p = d + (lenB p + 1); rw [Nat.add_right_comm, Nat.add_assoc],
        fun P hP u hu a => h3 P hP _ ⟨u, a, hu, rfl⟩⟩
  | false :: p, T, d, ⟨F, h⟩, hl =>
    match prefix_elim χ p _ (d + 1) h (fun _ ⟨u, hu, e⟩ => by rw [e, len_snoc', hl u hu]) with
    | ⟨T', h1, h2, h3⟩ => ⟨T', h1, fun v hv => by rw [h2 v hv]; show d + 1 + lenB p = d + (lenB p + 1); rw [Nat.add_right_comm, Nat.add_assoc],
        fun P hP u hu => ⟨F u, h3 P hP _ ⟨u, hu, rfl⟩⟩⟩

/-! ## blocks -/

def allN : Nat → DF → DF
  | 0, ψ => ψ
  | k + 1, ψ => .all (allN k ψ)

def exN : Nat → DF → DF
  | 0, ψ => ψ
  | k + 1, ψ => .ex (exN k ψ)

def dupT (T : Team D) (k : Nat) : Team D := fun w => ∃ u z, T u ∧ len z = k ∧ w = u ++ z

theorem allN_ok (ψ : DF) : (k : Nat) → (T : Team D) → (TS d0 I T (allN k ψ) ↔ TS d0 I (dupT T k) ψ)
  | 0, T => ts_congr d0 I ψ T (dupT T 0) (fun w => ⟨fun h => ⟨w, [], h, rfl, (app_nil' w).symm⟩,
      fun ⟨u, z, hu, hz, e⟩ => by
        cases z with
        | nil => rw [e, app_nil']; exact hu
        | cons _ _ => exact Nat.noConfusion hz⟩)
  | k + 1, T => (allN_ok ψ k _).trans (ts_congr d0 I ψ (dupT (fun u' => ∃ u a, T u ∧ u' = u ++ [a]) k) (dupT T (k + 1))
      (fun w => ⟨fun ⟨u1, z, ⟨u, a, hu, e1⟩, hz, e⟩ =>
        ⟨u, a :: z, hu, by show len z + 1 = k + 1; rw [hz], by rw [e, e1, app_assoc'']; rfl⟩,
      fun ⟨u, z, hu, hz, e⟩ => by
        cases z with
        | nil => exact Nat.noConfusion hz
        | cons a z => exact ⟨u ++ [a], z, ⟨u, a, hu, rfl⟩, Nat.succ.inj hz, by rw [e, app_assoc'']; rfl⟩⟩))

def img (T : Team D) (G : List D → List D) : Team D := fun x => ∃ w, T w ∧ x = w ++ G w

/-- the first L entries -/
def firstL : Nat → List D → List D
  | 0, _ => []
  | _ + 1, [] => []
  | L + 1, a :: u => a :: firstL L u

theorem firstL_app : (w v : List D) → firstL (len w) (w ++ v) = w
  | [], v => by cases v <;> rfl
  | a :: w, v => congrArg (a :: ·) (firstL_app w v)

def hd' : List D → D
  | [] => d0
  | a :: _ => a

def tl' : List D → List D
  | [] => []
  | _ :: u => u

theorem hd_tl {l : List D} {k : Nat} (h : len l = k + 1) : hd' d0 l :: tl' l = l := by
  cases l with
  | nil => exact Nat.noConfusion h
  | cons _ _ => rfl

theorem exN_elim (ψ : DF) : (k : Nat) → (T : Team D) → TS d0 I T (exN k ψ) →
    ∃ G : List D → List D, (∀ w, len (G w) = k) ∧ TS d0 I (img T G) ψ
  | 0, T, h => ⟨fun _ => [], fun _ => rfl, (ts_congr d0 I ψ T (img T (fun _ => [])) (fun x => ⟨fun h => ⟨x, h, (app_nil' x).symm⟩,
      fun ⟨w, hw, e⟩ => by rw [e, app_nil']; exact hw⟩)).1 h⟩
  | k + 1, T, ⟨F, h⟩ => match exN_elim ψ k _ h with
    | ⟨G1, hl, h1⟩ => ⟨fun w => F w :: G1 (w ++ [F w]), fun w => by show len _ + 1 = k + 1; rw [hl],
        (ts_congr d0 I ψ (img (fun u' => ∃ u, T u ∧ u' = u ++ [F u]) G1) (img T (fun w => F w :: G1 (w ++ [F w])))
          (fun x => ⟨fun ⟨x1, ⟨w, hw, e1⟩, e⟩ => ⟨w, hw, by rw [e, e1, app_assoc'']; rfl⟩,
            fun ⟨w, hw, e⟩ => ⟨w ++ [F w], ⟨w, hw, rfl⟩, by rw [e, app_assoc'']; rfl⟩⟩)).1 h1⟩

theorem exN_intro (ψ : DF) : (k : Nat) → (T : Team D) → (L : Nat) → (∀ w, T w → len w = L) →
    (G : List D → List D) → (∀ w, len (G w) = k) → TS d0 I (img T G) ψ → TS d0 I T (exN k ψ)
  | 0, T, _, _, G, hG, h => (ts_congr d0 I ψ (img T G) T (fun x => ⟨fun ⟨w, hw, e⟩ => by
        have : G w = [] := by
          have := hG w
          cases e' : G w with
          | nil => rfl
          | cons _ _ => rw [e'] at this; exact Nat.noConfusion this
        rw [e, this, app_nil']; exact hw,
      fun h => ⟨x, h, by
        have : G x = [] := by
          have := hG x
          cases e' : G x with
          | nil => rfl
          | cons _ _ => rw [e'] at this; exact Nat.noConfusion this
        rw [this, app_nil']⟩⟩)).1 h
  | k + 1, T, L, hl, G, hG, h => by
    let F : List D → D := fun w => hd' d0 (G (firstL L w))
    let T1 : Team D := fun u' => ∃ u, T u ∧ u' = u ++ [F u]
    let G' : List D → List D := fun x => tl' (G (firstL L x))
    have fw : ∀ w, T w → firstL L w = w := fun w hw => by
      have := firstL_app w []; rw [app_nil'] at this; rw [← hl w hw]; exact this
    have fw1 : ∀ w a, T w → firstL L (w ++ [a]) = w := fun w a hw => by rw [← hl w hw, firstL_app]
    have key : ∀ w, T w → w ++ [F w] ++ G' (w ++ [F w]) = w ++ G w := fun w hw => by
      show w ++ [hd' d0 (G (firstL L w))] ++ tl' (G (firstL L (w ++ [hd' d0 (G (firstL L w))]))) = w ++ G w
      rw [fw1 w _ hw, fw w hw, app_assoc'']
      exact congrArg (w ++ ·) (hd_tl d0 (hG w))
    refine ⟨F, exN_intro ψ k T1 (L + 1) (fun _ ⟨w, hw, e⟩ => by rw [e, len_snoc', hl w hw]) G'
      (fun x => by
        show len (tl' (G (firstL L x))) = k
        have := hG (firstL L x)
        cases e : G (firstL L x) with
        | nil => rw [e] at this; exact Nat.noConfusion this
        | cons _ t => rw [e] at this; exact Nat.succ.inj this) ?_⟩
    exact (ts_congr d0 I ψ (img T G) (img T1 G') (fun x => ⟨fun ⟨w, hw, e⟩ => ⟨w ++ [F w], ⟨w, hw, rfl⟩, by rw [e, key w hw]⟩,
      fun ⟨x1, ⟨w, hw, e1⟩, e⟩ => ⟨w, hw, by rw [e, e1, key w hw]⟩⟩)).1 h

end DE

end Found

#print axioms Found.DE.prefix_intro
#print axioms Found.DE.prefix_elim
#print axioms Found.DE.allN_ok
#print axioms Found.DE.exN_elim
#print axioms Found.DE.exN_intro
#print axioms Found.DE.firstL_app
#print axioms Found.DE.hd_tl
