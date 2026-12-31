/-
  T153 ((infinity,1)-categories), part 6. found/IC6 — joins of maps in the
  simplex category: for x : [a'] -> [a] and y : [b'] -> [b] the join
  x * y : [a'+1+b'] -> [a+1+b] acts as x on the first a'+1 vertices and as
  y (shifted by a+1) on the rest.  It is monotone and bounded, respects
  pointwise equality, preserves identities and composites — the
  combinatorics behind slices X_/p and coslices X_p/ (limits, colimits).
  Defined by structural recursion (no subtraction).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.IC5

namespace Found

namespace IC

open Simp

/-- jf N d g c: the first c values from d, then N + g -/
def jf (N : Nat) (d g : Nat → Nat) : Nat → Nat → Nat
  | 0, i => N + g i
  | _ + 1, 0 => d 0
  | c + 1, i + 1 => jf N (fun t => d (t + 1)) g c i

theorem jf_front (N : Nat) (g : Nat → Nat) : (c : Nat) → (d : Nat → Nat) → (i : Nat) → i < c → jf N d g c i = d i
  | 0, _, i, h => absurd h (Nat.not_lt_zero i)
  | _ + 1, _, 0, _ => rfl
  | c + 1, d, i + 1, h => jf_front N g c (fun t => d (t + 1)) i (Nat.lt_of_succ_lt_succ h)

theorem jf_back (N : Nat) (g : Nat → Nat) : (c : Nat) → (d : Nat → Nat) → (j : Nat) → jf N d g c (j + c) = N + g j
  | 0, _, _ => rfl
  | c + 1, d, j => jf_back N g c (fun t => d (t + 1)) j

theorem split_ic : (c i : Nat) → i < c ∨ ∃ j, i = j + c
  | 0, i => .inr ⟨i, rfl⟩
  | c + 1, 0 => .inl (Nat.succ_pos c)
  | c + 1, i + 1 => match split_ic c i with
    | .inl h => .inl (Nat.succ_lt_succ h)
    | .inr ⟨j, e⟩ => .inr ⟨j, congrArg Nat.succ e⟩

theorem not_back_lt {j c : Nat} (h : j + c < c) : False :=
  Nat.lt_irrefl c (Nat.lt_of_le_of_lt (Nat.le_add_left c j) h)

theorem le_cancel_r {j b : Nat} : (c : Nat) → j + c ≤ b + c → j ≤ b
  | 0, h => h
  | c + 1, h => le_cancel_r c (Nat.le_of_succ_le_succ h)

theorem add_cancel_r {j j' : Nat} : (c : Nat) → j + c = j' + c → j = j'
  | 0, h => h
  | c + 1, h => add_cancel_r c (Nat.noConfusion h id)

theorem back_le {j c b : Nat} (h : j + c ≤ c + b) : j ≤ b := by
  rw [Nat.add_comm c b] at h
  exact le_cancel_r c h

theorem back_lt {j c b : Nat} (h : j + c < c + b) : j < b := by
  rw [Nat.add_comm c b] at h
  exact Nat.lt_of_add_lt_add_right h

variable {a' a b' b : Nat}

/-- the join of two maps of the simplex category -/
def jmap (x : DHom a' a) (y : DHom b' b) (i : Nat) : Nat := jf (a + 1) x.f y.f (a' + 1) i

theorem jmap_front (x : DHom a' a) (y : DHom b' b) {i : Nat} (h : i < a' + 1) : jmap x y i = x.f i :=
  jf_front (a + 1) y.f (a' + 1) x.f i h

theorem jmap_back (x : DHom a' a) (y : DHom b' b) (j : Nat) : jmap x y (j + (a' + 1)) = a + 1 + y.f j :=
  jf_back (a + 1) y.f (a' + 1) x.f j

theorem front_le_back (x : DHom a' a) {i : Nat} (h : i < a' + 1) (k : Nat) : x.f i ≤ a + 1 + k :=
  Nat.le_trans (x.bound i (Nat.le_of_lt_succ h)) (Nat.le_trans (Nat.le_succ a) (Nat.le_add_right _ k))

theorem jmap_mono (x : DHom a' a) (y : DHom b' b) (i : Nat) (hi : i < a' + 1 + b') :
    jmap x y i ≤ jmap x y (i + 1) :=
  match split_ic (a' + 1) i, split_ic (a' + 1) (i + 1) with
  | .inl h, .inl h' => by
    rw [jmap_front x y h, jmap_front x y h']
    exact x.mono i (Nat.lt_of_succ_lt_succ h')
  | .inl h, .inr ⟨j', e'⟩ => by
    rw [jmap_front x y h, e', jmap_back x y j']
    exact front_le_back x h _
  | .inr ⟨j, e⟩, .inl h' => absurd (Nat.lt_of_succ_lt (e ▸ h')) (fun h'' => not_back_lt h'')
  | .inr ⟨j, e⟩, .inr ⟨j', e'⟩ => by
    have ej : j' = j + 1 := add_cancel_r (a' + 1) (e'.symm.trans (by rw [e, Nat.succ_add]))
    rw [e', jmap_back x y j', e, jmap_back x y j, ej]
    exact Nat.add_le_add_left (y.mono j (back_lt (e ▸ hi))) _

theorem jmap_bound (x : DHom a' a) (y : DHom b' b) (i : Nat) (hi : i ≤ a' + 1 + b') : jmap x y i ≤ a + 1 + b :=
  match split_ic (a' + 1) i with
  | .inl h => by rw [jmap_front x y h]; exact front_le_back x h b
  | .inr ⟨j, e⟩ => by
    rw [e, jmap_back x y j]
    exact Nat.add_le_add_left (y.bound j (back_le (e ▸ hi))) _

def J (x : DHom a' a) (y : DHom b' b) : DHom (a' + 1 + b') (a + 1 + b) :=
  ⟨jmap x y, jmap_mono x y, jmap_bound x y⟩

/-- identities and composites of the simplex category, as maps (definitionally those of Delta) -/
def dId (n : Nat) : DHom n n := ⟨fun i => i, fun _ _ => Nat.le_succ _, fun _ h => h⟩

def dComp {n m k : Nat} (x : DHom n m) (y : DHom m k) : DHom n k :=
  ⟨fun i => y.f (x.f i), fun i hi => Simp.Delta.mono_of_succ y (x.mono i hi) (x.bound (i + 1) hi),
    fun i hi => y.bound _ (x.bound i hi)⟩

/-- J respects pointwise equality -/
theorem J_resp {x x' : DHom a' a} {y y' : DHom b' b} (hx : ∀ i, i ≤ a' → x.f i = x'.f i)
    (hy : ∀ j, j ≤ b' → y.f j = y'.f j) : ∀ i, i ≤ a' + 1 + b' → (J x y).f i = (J x' y').f i := fun i hi =>
  match split_ic (a' + 1) i with
  | .inl h => (jmap_front x y h).trans ((hx i (Nat.le_of_lt_succ h)).trans (jmap_front x' y' h).symm)
  | .inr ⟨j, e⟩ => by
    show jmap x y i = jmap x' y' i
    rw [e, jmap_back x y j, jmap_back x' y' j, hy j (back_le (e ▸ hi))]

/-- J preserves identities -/
theorem J_id (a' b' : Nat) : ∀ i, i ≤ a' + 1 + b' →
    (J (dId a') (dId b')).f i = i := fun i _ =>
  match split_ic (a' + 1) i with
  | .inl h => jmap_front _ _ h
  | .inr ⟨j, e⟩ => by
    show jmap _ _ i = i
    rw [e, jmap_back]
    exact Nat.add_comm _ _

variable {a'' b'' : Nat}

/-- J preserves composites -/
theorem J_comp (x : DHom a'' a') (x2 : DHom a' a) (y : DHom b'' b') (y2 : DHom b' b) :
    ∀ i, i ≤ a'' + 1 + b'' → (J x2 y2).f ((J x y).f i) =
      (J (dComp x x2) (dComp y y2)).f i := fun i _ =>
  match split_ic (a'' + 1) i with
  | .inl h => by
    show jmap x2 y2 (jmap x y i) = jmap _ _ i
    rw [jmap_front x y h, jmap_front _ _ h, jmap_front x2 y2 (Nat.lt_succ_of_le (x.bound i (Nat.le_of_lt_succ h)))]
    rfl
  | .inr ⟨j, e⟩ => by
    show jmap x2 y2 (jmap x y i) = jmap _ _ i
    rw [e, jmap_back x y j, jmap_back _ _ j, Nat.add_comm (a' + 1), jmap_back x2 y2]
    rfl

end IC

end Found

#print axioms Found.IC.jmap_mono
#print axioms Found.IC.J
#print axioms Found.IC.J_resp
#print axioms Found.IC.J_id
#print axioms Found.IC.J_comp
#print axioms Found.IC.jf_front
#print axioms Found.IC.jf_back
#print axioms Found.IC.split_ic
#print axioms Found.IC.not_back_lt
#print axioms Found.IC.le_cancel_r
#print axioms Found.IC.add_cancel_r
#print axioms Found.IC.back_le
#print axioms Found.IC.back_lt
#print axioms Found.IC.jmap_front
#print axioms Found.IC.jmap_back
#print axioms Found.IC.front_le_back
#print axioms Found.IC.jmap_bound
