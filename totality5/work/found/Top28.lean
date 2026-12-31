/-
  T193 (topological), part 28. found/Top28 — an interchange step in
  explicit form (a prefix, the two swapped layers, a suffix), the
  transposition of two neighbouring numbers, and agreement of the level
  data of two layer lists below a level where their layers agree, and above
  a level from which their layers agree.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Top27

namespace Found

namespace TP

open DetChain LibRing SD

variable {S : Sig}

/-- the two layers before and after an interchange -/
def ly1 (X M Y : Ob) (g1 g2 : S.G) : Ly S := ⟨X, g1, M ++ S.dom g2 ++ Y⟩
def ly2 (X M Y : Ob) (g1 g2 : S.G) : Ly S := ⟨X ++ S.cod g1 ++ M, g2, Y⟩
def ly2' (X M Y : Ob) (g1 g2 : S.G) : Ly S := ⟨X ++ S.dom g1 ++ M, g2, Y⟩
def ly1' (X M Y : Ob) (g1 g2 : S.G) : Ly S := ⟨X, g1, M ++ S.cod g2 ++ Y⟩

theorem istep_form {D D' : List (Ly S)} (h : IStep D D') : ∃ (P : List (Ly S)) (X M Y : Ob) (g1 g2 : S.G) (T : List (Ly S)),
    D = P ++ ly1 X M Y g1 g2 :: ly2 X M Y g1 g2 :: T ∧ D' = P ++ ly2' X M Y g1 g2 :: ly1' X M Y g1 g2 :: T := by
  induction h with
  | @here X M Y R1 L2 L2' R1' g1 g2 Q e1 e2 e3 e4 =>
    subst e1; subst e2; subst e3; subst e4
    exact ⟨[], X, M, Y, g1, g2, Q, rfl, rfl⟩
  | cons l _ ih =>
    match ih with
    | ⟨P, X, M, Y, g1, g2, T, a, b⟩ => exact ⟨l :: P, X, M, Y, g1, g2, T, by rw [a]; rfl, by rw [b]; rfl⟩

/-! ## lists with a prefix -/

theorem lget_pre : (P L : List (Ly S)) → (k : Nat) → k < P.length → lget (P ++ L) k = lget P k
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _, 0, _ => rfl
  | _ :: P, L, k + 1, h => lget_pre P L k (Nat.lt_of_succ_lt_succ h)

theorem lget_post : (P L : List (Ly S)) → (j : Nat) → lget (P ++ L) (P.length + j) = lget L j
  | [], L, j => by show lget L (0 + j) = _; rw [Nat.zero_add]
  | a :: P, L, j => by
    show lget (a :: (P ++ L)) (P.length + 1 + j) = _
    rw [Nat.add_right_comm]; exact lget_post P L j

theorem ldrop_post : (P L : List (Ly S)) → (j : Nat) → ldrop (P ++ L) (P.length + j) = ldrop L j
  | [], L, j => by show ldrop L (0 + j) = _; rw [Nat.zero_add]
  | a :: P, L, j => by
    show ldropN (P.length + 1 + j) (a :: (P ++ L)) = _
    rw [Nat.add_right_comm]; exact ldrop_post P L j

theorem len_app {α : Type} (a b : List α) : (a ++ b).length = a.length + b.length := lenA a b

/-! ## agreement below a level -/

theorem bwStep_congr (A : Ob) (k : Nat) (l : Ly S) {prev prev' : Nat → Nat × Nat} (h : ∀ p, prev p = prev' p) (p : Nat) :
    bwStep A k l prev p = bwStep A k l prev' p := by
  unfold bwStep
  match Nat.decLt p l.L.length with
  | isTrue _ => exact h p
  | isFalse _ =>
    match Nat.decLt p (l.L.length + (S.cod l.g).length) with
    | isTrue _ => rfl
    | isFalse _ => exact h _

theorem bw_agree (A : Ob) {D D' : List (Ly S)} {m : Nat} (hl : ∀ k, k < m → lget D k = lget D' k) :
    (k : Nat) → k ≤ m → ∀ p, bw A D k p = bw A D' k p
  | 0, _, _ => rfl
  | k + 1, hk, p => by
    have ih := bw_agree A hl k (Nat.le_of_succ_le hk)
    have e := hl k (Nat.lt_of_succ_le hk)
    show (match lget D k with
      | none => bw A D k p
      | some l => bwStep A k l (bw A D k) p) = (match lget D' k with
      | none => bw A D' k p
      | some l => bwStep A k l (bw A D' k) p)
    rw [e]
    match lget D' k with
    | none => exact ih p
    | some l => exact bwStep_congr A k l ih p

theorem lev_agree (A : Ob) {D D' : List (Ly S)} {m : Nat} (hl : ∀ k, k < m → lget D k = lget D' k) :
    (k : Nat) → k ≤ m → lev A D k = lev A D' k
  | 0, _ => rfl
  | k + 1, hk => by
    have ih := lev_agree A hl k (Nat.le_of_succ_le hk)
    show (match lget D k with
      | some l => l.L ++ S.cod l.g ++ l.R
      | none => lev A D k) = (match lget D' k with
      | some l => l.L ++ S.cod l.g ++ l.R
      | none => lev A D' k)
    rw [hl k (Nat.lt_of_succ_le hk)]
    match lget D' k with
    | none => exact ih
    | some _ => rfl

/-! ## the transposition of s and s + 1 -/

def tau (s n : Nat) : Nat :=
  match Nat.decEq n s with
  | isTrue _ => s + 1
  | isFalse _ => match Nat.decEq n (s + 1) with
    | isTrue _ => s
    | isFalse _ => n

theorem tau_s (s : Nat) : tau s s = s + 1 := by
  unfold tau
  match Nat.decEq s s with
  | isTrue _ => rfl
  | isFalse h => exact absurd rfl h

theorem tau_s1 (s : Nat) : tau s (s + 1) = s := by
  unfold tau
  match Nat.decEq (s + 1) s with
  | isTrue h => exact absurd h (Nat.succ_ne_self s)
  | isFalse _ =>
    match Nat.decEq (s + 1) (s + 1) with
    | isTrue _ => rfl
    | isFalse h => exact absurd rfl h

theorem tau_o {s n : Nat} (h1 : n ≠ s) (h2 : n ≠ s + 1) : tau s n = n := by
  unfold tau
  match Nat.decEq n s with
  | isTrue h => exact absurd h h1
  | isFalse _ =>
    match Nat.decEq n (s + 1) with
    | isTrue h => exact absurd h h2
    | isFalse _ => rfl

theorem tau_lt {s n : Nat} (h : n < s) : tau s n = n :=
  tau_o (Nat.ne_of_lt h) (Nat.ne_of_lt (Nat.lt_succ_of_lt h))

theorem tau_gt {s n : Nat} (h : s + 1 < n) : tau s n = n :=
  tau_o (fun e => by rw [e] at h; exact Nat.lt_irrefl _ (Nat.lt_trans (Nat.lt_succ_self _) h))
    (fun e => by rw [e] at h; exact Nat.lt_irrefl _ h)

theorem tau_tau (s n : Nat) : tau s (tau s n) = n :=
  match Nat.decEq n s with
  | isTrue e => by rw [e, tau_s, tau_s1]
  | isFalse n1 => match Nat.decEq n (s + 1) with
    | isTrue e => by rw [e, tau_s1, tau_s]
    | isFalse n2 => by rw [tau_o n1 n2, tau_o n1 n2]

def tw (s : Nat) (e : Nat × Nat) : Nat × Nat := (tau s e.1, e.2)

end TP

end Found

#print axioms Found.TP.istep_form
#print axioms Found.TP.lget_post
#print axioms Found.TP.bw_agree
#print axioms Found.TP.lev_agree
#print axioms Found.TP.tau_tau
#print axioms Found.TP.lget_pre
#print axioms Found.TP.ldrop_post
#print axioms Found.TP.len_app
#print axioms Found.TP.bwStep_congr
#print axioms Found.TP.tau_s
#print axioms Found.TP.tau_s1
#print axioms Found.TP.tau_o
#print axioms Found.TP.tau_lt
#print axioms Found.TP.tau_gt
