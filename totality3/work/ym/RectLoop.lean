/-
  ym/RectLoop — T45, cycle 93 (Lad1-inst step 4): the R × T rectangle loop on Z^d and |A| ≥ RT.

  The rectangle with lower-left corner x0 :: y0 :: z in the (0,1)-plane has boundary links
    horizontal (dir 0) at rows y0, y0 + T, columns x0 ≤ a < x0 + R;  vertical (dir 1) at columns x0, x0 + R, rows y0 ≤ b < y0 + T.
    flux_rect        for x0 ≤ i < x0 + R, y0 ≤ j < y0 + T the loop vector has odd φ_{ij}-flux (only the left link of row j counts)
    sqs              the RT squares, duplicate-free, of length R * T
    rect_area        every plaquette set A with n_rect + ∂A even has |A| ≥ R T  (hypothesis hm of AreaUpper.area_upper with m = RT)

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.AreaZd

namespace RectLoop

open YMChain GKS Count StrongZ2 Closure Factor Tail InjCount ZdLinks ZdDegree Degree AreaBound Flux AreaZd

def tl2 : List Nat → List Nat
  | [] => []
  | [_] => []
  | _ :: _ :: w => w

def bdR (x0 y0 R T : Nat) (z : List Nat) (l : Lk) : Bool :=
  decide ((l.2 = 0 ∧ tl2 l.1 = z ∧ (nthN l.1 1 = y0 ∨ nthN l.1 1 = y0 + T) ∧ x0 ≤ nthN l.1 0 ∧ nthN l.1 0 < x0 + R) ∨
    (l.2 = 1 ∧ tl2 l.1 = z ∧ (nthN l.1 0 = x0 ∨ nthN l.1 0 = x0 + R) ∧ y0 ≤ nthN l.1 1 ∧ nthN l.1 1 < y0 + T))

def nRect (LL : List Lk) (x0 y0 R T : Nat) (z : List Nat) : List Nat :=
  LL.map (fun l => if bdR x0 y0 R T z l = true then 1 else 0)

theorem wsum_ind (φ g : Lk → Bool) : ∀ LL : List Lk,
    wsum (LL.map φ) (LL.map (fun l => if g l = true then 1 else 0)) = cnt (LL.map (fun l => φ l && g l))
  | [] => rfl
  | l :: LL => by
    show (if φ l = true then (if g l = true then 1 else 0) else 0) + wsum (LL.map φ) (LL.map (fun l => if g l = true then 1 else 0))
      = cnt ((φ l && g l) :: LL.map (fun l => φ l && g l))
    rw [wsum_ind φ g LL]
    cases φ l <;> cases g l
    · exact Nat.zero_add _
    · exact Nat.zero_add _
    · exact Nat.zero_add _
    · exact Nat.add_comm _ _

/-- **The rectangle has odd flux through each of its squares.** -/
theorem flux_rect (LL : List Lk) (hLL : nodupL LL) (hLd : ∀ l, memL l LL → 2 ≤ l.1.length)
    (x0 y0 R T : Nat) (z : List Nat) (i j : Nat) (hi : x0 ≤ i ∧ i < x0 + R) (hj : y0 ≤ j ∧ j < y0 + T)
    (hq : memL (x0 :: j :: z, 1) LL) :
    parity (wsum (LL.map (phi i j)) (nRect LL x0 y0 R T z)) = false := by
  unfold nRect
  rw [wsum_ind]
  have hFq : (phi i j (x0 :: j :: z, 1) && bdR x0 y0 R T z (x0 :: j :: z, 1)) = true := by
    have h1 : phi i j (x0 :: j :: z, 1) = true := phi_t i j (x0 :: j :: z) rfl hi.1
    rw [h1]
    exact decide_eq_true (Or.inr ⟨rfl, rfl, Or.inl rfl, hj.1, hj.2⟩)
  rw [cnt_sub (fun l => phi i j l && bdR x0 y0 R T z l) LL hLL [(x0 :: j :: z, 1)] ⟨fun h => h, trivial⟩
    (fun l hl => by
      cases hl with
      | inl e => rw [e]; exact hq
      | inr h => exact h.elim)
    (fun l hl hF => by
      have hp : phi i j l = true := by
        cases e : phi i j l with
        | true => rfl
        | false => rw [e, Bool.false_and] at hF; exact hF
      have hb : bdR x0 y0 R T z l = true := by
        cases e : bdR x0 y0 R T z l with
        | true => rfl
        | false => rw [e, Bool.and_false] at hF; exact hF
      have c := of_decide_eq_true hp
      have cb := of_decide_eq_true hb
      have hlen := hLd l hl
      obtain ⟨pt, μ⟩ := l
      cases pt with
      | nil => exact absurd hlen (Nat.not_succ_le_zero 1)
      | cons a pt =>
        cases pt with
        | nil => exact absurd hlen (Nat.not_succ_le_self 1)
        | cons b w =>
          have c1 : μ = 1 := c.1
          have c2 : b = j := c.2.1
          have c3 : a ≤ i := c.2.2
          cases cb with
          | inl h => rw [c1] at h; exact Nat.noConfusion h.1
          | inr h =>
            have hw : w = z := h.2.1
            have ha : a = x0 := by
              cases h.2.2.1 with
              | inl e => exact e
              | inr e =>
                have : x0 + R ≤ i := by rw [← e]; exact c3
                exact absurd (Nat.lt_of_lt_of_le hi.2 this) (Nat.lt_irrefl _)
            rw [c1, c2, hw, ha]
            exact Or.inl rfl)]
  show parity (cnt [phi i j (x0 :: j :: z, 1) && bdR x0 y0 R T z (x0 :: j :: z, 1)]) = false
  rw [hFq]
  rfl

def rowL (a y0 : Nat) : Nat → List (Nat × Nat)
  | 0 => []
  | T + 1 => (a, y0 + T) :: rowL a y0 T

def sqs (x0 y0 T : Nat) : Nat → List (Nat × Nat)
  | 0 => []
  | R + 1 => rowL (x0 + R) y0 T ++ sqs x0 y0 T R

theorem len_app {α : Type} : ∀ l₁ l₂ : List α, (l₁ ++ l₂).length = l₁.length + l₂.length
  | [], l₂ => (Nat.zero_add _).symm
  | _ :: l₁, l₂ => by
    show (l₁ ++ l₂).length + 1 = l₁.length + 1 + l₂.length
    rw [len_app l₁ l₂, Nat.succ_add]

theorem mem_app {α : Type} (x : α) : ∀ l₁ l₂ : List α, memL x (l₁ ++ l₂) → memL x l₁ ∨ memL x l₂
  | [], _, h => Or.inr h
  | _ :: l₁, l₂, h => by
    cases h with
    | inl e => exact Or.inl (Or.inl e)
    | inr h' =>
      cases mem_app x l₁ l₂ h' with
      | inl h1 => exact Or.inl (Or.inr h1)
      | inr h2 => exact Or.inr h2

theorem nodup_app {α : Type} [DecidableEq α] : ∀ l₁ l₂ : List α, nodupL l₁ → nodupL l₂ →
    (∀ x, memL x l₁ → ¬ memL x l₂) → nodupL (l₁ ++ l₂)
  | [], _, _, h2, _ => h2
  | a :: l₁, l₂, h1, h2, hd => ⟨fun hm => by
      cases mem_app a l₁ l₂ hm with
      | inl h => exact h1.1 h
      | inr h => exact hd a (Or.inl rfl) h,
    nodup_app l₁ l₂ h1.2 h2 (fun x hx => hd x (Or.inr hx))⟩

theorem len_rowL (a y0 : Nat) : ∀ T, (rowL a y0 T).length = T
  | 0 => rfl
  | T + 1 => congrArg Nat.succ (len_rowL a y0 T)

theorem len_sqs (x0 y0 T : Nat) : ∀ R, (sqs x0 y0 T R).length = R * T
  | 0 => (Nat.zero_mul T).symm
  | R + 1 => by
    show (rowL (x0 + R) y0 T ++ sqs x0 y0 T R).length = (R + 1) * T
    rw [len_app, len_rowL, len_sqs x0 y0 T R, Nat.succ_mul, Nat.add_comm]

theorem mem_rowL (a y0 : Nat) : ∀ T (s : Nat × Nat), memL s (rowL a y0 T) → s.1 = a ∧ y0 ≤ s.2 ∧ s.2 < y0 + T
  | 0, _, h => h.elim
  | T + 1, s, h => by
    cases h with
    | inl e => rw [e]; exact ⟨rfl, Nat.le_add_right _ _, Nat.lt_succ_self _⟩
    | inr h' =>
      have ih := mem_rowL a y0 T s h'
      exact ⟨ih.1, ih.2.1, Nat.lt_trans ih.2.2 (Nat.lt_succ_self _)⟩

theorem nodup_rowL (a y0 : Nat) : ∀ T, nodupL (rowL a y0 T)
  | 0 => trivial
  | T + 1 => ⟨fun h => Nat.lt_irrefl _ (mem_rowL a y0 T _ h).2.2, nodup_rowL a y0 T⟩

theorem mem_sqs (x0 y0 T : Nat) : ∀ R (s : Nat × Nat), memL s (sqs x0 y0 T R) →
    (x0 ≤ s.1 ∧ s.1 < x0 + R) ∧ (y0 ≤ s.2 ∧ s.2 < y0 + T)
  | 0, _, h => h.elim
  | R + 1, s, h => by
    cases mem_app s _ _ h with
    | inl h1 =>
      have r := mem_rowL (x0 + R) y0 T s h1
      rw [r.1]
      exact ⟨⟨Nat.le_add_right _ _, Nat.lt_succ_self _⟩, r.2⟩
    | inr h2 =>
      have ih := mem_sqs x0 y0 T R s h2
      exact ⟨⟨ih.1.1, Nat.lt_trans ih.1.2 (Nat.lt_succ_self _)⟩, ih.2⟩

theorem nodup_sqs (x0 y0 T : Nat) : ∀ R, nodupL (sqs x0 y0 T R)
  | 0 => trivial
  | R + 1 => nodup_app _ _ (nodup_rowL _ _ _) (nodup_sqs x0 y0 T R) (fun s h1 h2 => by
      have r := mem_rowL (x0 + R) y0 T s h1
      have m := mem_sqs x0 y0 T R s h2
      rw [r.1] at m
      exact Nat.lt_irrefl _ m.1.2)

/-- **Area lower bound for the rectangle: |A| ≥ R T.** -/
theorem rect_area (d : Nat) (LL : List Lk) (hLL : nodupL LL) (hLd : ∀ l, memL l LL → 2 ≤ l.1.length)
    (Pn : List Pq) (hv : ∀ p, memL p Pn → valid d p) (hcov : ∀ p, memL p Pn → ∀ l, linkIn l p = true → memL l LL)
    (x0 y0 R T : Nat) (z : List Nat) (hq : ∀ j, y0 ≤ j → j < y0 + T → memL (x0 :: j :: z, 1) LL)
    (A : List Bool) (hev : evenAll (zadd (nRect LL x0 y0 R T z) (bdS (Pn.map (vec LL)) A)) = true) :
    R * T ≤ cnt A := by
  rw [← len_sqs x0 y0 T R]
  exact area_Zd d LL hLL Pn hv hcov _ (sqs x0 y0 T R) (nodup_sqs x0 y0 T R)
    (fun s hs => by
      have m := mem_sqs x0 y0 T R s hs
      exact flux_rect LL hLL hLd x0 y0 R T z s.1 s.2 m.1 m.2 (hq s.2 m.2.1 m.2.2)) A hev

end RectLoop

#print axioms RectLoop.flux_rect
#print axioms RectLoop.len_sqs
#print axioms RectLoop.rect_area
