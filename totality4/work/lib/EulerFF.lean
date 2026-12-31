/-
  lib/EulerFF.lean — T46 shared library, cycle 248: Euler's criterion for a general finite field.

  Finite field data (LibFFSum: integral domain, 1 ≠ 0, els duplicate-free and exhaustive, |els| = q = n + 2, Fermat), q − 1 = n + 1 = 2h:
    euler_pm      x ≠ 0 ⇒ x^h = 1 ∨ x^h = −1
    euler_sq      y ≠ 0 ⇒ (y²)^h = 1
    euler_hard    x^h = 1 ⇒ ∃ y, y² = x
  Proof: half-list H (go) choosing exactly one of u and −u among the units — their squares are distinct, |H| ≥ h, all roots of X^h = 1.
  If x is not among them there are h + 1 roots (contradicting FFSum.roots_le).
  (Fills the euler_pm, euler_sq, euler_hard fields of agent1 lang/FinField.FF from any finite field data.)
  Lean 4 core only, no axioms (List.length_append·length_map·exists_of_mem_map use propext, so written directly).
-/
import lib.FFInst
import lib.CentralBinom2

namespace LibEulerFF
open DetChain LibRing LibSum LibSemi LibFFSum LibDist LibPoly LibLegSum

section Lists
variable {A B : Type}

theorem len_app : ∀ l m : List A, (l ++ m).length = l.length + m.length
  | [], m => by show m.length = 0 + m.length; lib_nat
  | _ :: l, m => by show (l ++ m).length + 1 = (l.length + 1) + m.length; rw [len_app l m]; lib_nat

theorem len_map (f : A → B) : ∀ l : List A, (l.map f).length = l.length
  | [] => rfl
  | _ :: l => by show (l.map f).length + 1 = l.length + 1; rw [len_map f l]

theorem mem_map_inv (f : A → B) {y : B} : ∀ {l : List A}, y ∈ l.map f → ∃ a, a ∈ l ∧ f a = y
  | [], h => nomatch h
  | a :: l, h => by
    cases h with
    | head => exact ⟨a, .head _, rfl⟩
    | tail _ h' =>
      obtain ⟨b, hb, e⟩ := mem_map_inv f h'
      exact ⟨b, .tail _ hb, e⟩

theorem mem_app_l {x : A} : ∀ {l : List A} (m : List A), x ∈ l → x ∈ l ++ m
  | [], _, h => nomatch h
  | _ :: _, m, h => by
    cases h with
    | head => exact .head _
    | tail _ h' => exact .tail _ (mem_app_l m h')

theorem mem_app_r {x : A} : ∀ (l : List A) {m : List A}, x ∈ m → x ∈ l ++ m
  | [], _, h => h
  | _ :: l, _, h => .tail _ (mem_app_r l h)
end Lists

variable {R : Type} [DecidableEq R] (K : CRing R)

def memB (a : R) : List R → Bool
  | [] => false
  | b :: l => decide (a = b) || memB a l

theorem mem_of_memB {a : R} : ∀ {l : List R}, memB a l = true → a ∈ l
  | [], h => Bool.noConfusion h
  | b :: l, h => by
    by_cases e : a = b
    · rw [e]; exact .head _
    · have h' : memB a l = true := by
        have : (decide (a = b) || memB a l) = true := h
        rw [decide_eq_false e] at this; exact this
      exact .tail _ (mem_of_memB h')

theorem not_mem_of_memB {a : R} : ∀ {l : List R}, memB a l = false → a ∉ l
  | [], _, h' => nomatch h'
  | b :: l, h, h' => by
    by_cases e : a = b
    · have : (decide (a = b) || memB a l) = false := h
      rw [decide_eq_true e] at this; exact Bool.noConfusion this
    · have h2 : memB a l = false := by
        have : (decide (a = b) || memB a l) = false := h
        rw [decide_eq_false e] at this; exact this
      cases h' with
      | head => exact e rfl
      | tail _ h3 => exact not_mem_of_memB h2 h3

/-- Half-list: insert u only when −u is not already present. -/
def go : List R → List R → List R
  | acc, [] => acc
  | acc, u :: l => cond (memB (K.neg u) acc) (go acc l) (go (u :: acc) l)

theorem go_sup {x : R} : ∀ (l acc : List R), x ∈ acc → x ∈ go K acc l
  | [], _, h => h
  | u :: l, acc, h => by
    show x ∈ cond (memB (K.neg u) acc) (go K acc l) (go K (u :: acc) l)
    cases memB (K.neg u) acc
    · exact go_sup l (u :: acc) (.tail _ h)
    · exact go_sup l acc h

theorem go_cover {u : R} : ∀ (l acc : List R), u ∈ l → u ∈ go K acc l ∨ K.neg u ∈ go K acc l
  | [], _, h => nomatch h
  | v :: l, acc, h => by
    show u ∈ cond (memB (K.neg v) acc) (go K acc l) (go K (v :: acc) l)
      ∨ K.neg u ∈ cond (memB (K.neg v) acc) (go K acc l) (go K (v :: acc) l)
    cases h with
    | head =>
      cases hb : memB (K.neg u) acc
      · exact Or.inl (go_sup K l (u :: acc) (.head _))
      · exact Or.inr (go_sup K l acc (mem_of_memB hb))
    | tail _ h' =>
      cases memB (K.neg v) acc
      · exact go_cover l (v :: acc) h'
      · exact go_cover l acc h'

theorem go_sub {x : R} : ∀ (l acc : List R), x ∈ go K acc l → x ∈ acc ∨ x ∈ l
  | [], _, h => Or.inl h
  | u :: l, acc, h => by
    have h0 : x ∈ cond (memB (K.neg u) acc) (go K acc l) (go K (u :: acc) l) := h
    cases hb : memB (K.neg u) acc
    · rw [hb] at h0
      cases go_sub l (u :: acc) h0 with
      | inl h1 =>
        cases h1 with
        | head => exact Or.inr (.head _)
        | tail _ h2 => exact Or.inl h2
      | inr h1 => exact Or.inr (.tail _ h1)
    · rw [hb] at h0
      cases go_sub l acc h0 with
      | inl h1 => exact Or.inl h1
      | inr h1 => exact Or.inr (.tail _ h1)

def sq (y : R) : R := K.mul y y

omit [DecidableEq R] in
theorem sq_eq (hK : NoZD K) (a u : R) (h : sq K a = sq K u) : a = u ∨ a = K.neg u := by
  have e : K.mul (K.add a (K.neg u)) (K.add a u) = K.zero := by
    have : K.mul (K.add a (K.neg u)) (K.add a u) = K.add (sq K a) (K.neg (sq K u)) := by unfold sq; lib_ring
    rw [this, h]; lib_ring
  cases hK _ _ e with
  | inl e1 =>
    left
    have : a = K.add (K.add a (K.neg u)) u := by lib_ring
    rw [e1] at this; rw [this]; lib_ring
  | inr e2 =>
    right
    have : a = K.add (K.add a u) (K.neg u) := by lib_ring
    rw [e2] at this; rw [this]; lib_ring

/-- The squares are distinct (invariant). -/
theorem go_sq (hK : NoZD K) : ∀ (l acc : List R), Dist l → (∀ a, a ∈ acc → a ∉ l) → Dist (acc.map (sq K)) →
    Dist ((go K acc l).map (sq K))
  | [], _, _, _, h => h
  | u :: l, acc, ⟨hu, hl⟩, hdis, hs => by
    show Dist ((cond (memB (K.neg u) acc) (go K acc l) (go K (u :: acc) l)).map (sq K))
    cases hb : memB (K.neg u) acc
    · refine go_sq hK l (u :: acc) hl ?_ ⟨?_, hs⟩
      · intro a ha hal
        cases ha with
        | head => exact hu u hal rfl
        | tail _ ha' => exact hdis a ha' (.tail _ hal)
      · intro b hb' e
        obtain ⟨a, ha, ea⟩ := mem_map_inv (sq K) hb'
        rw [← ea] at e
        cases sq_eq K hK a u e with
        | inl e1 => rw [e1] at ha; exact hdis u ha (.head _)
        | inr e2 => rw [e2] at ha; exact not_mem_of_memB hb ha
    · exact go_sq hK l acc hl (fun a ha hal => hdis a ha (.tail _ hal)) hs

section FF
variable (hK : NoZD K) (h10 : K.one ≠ K.zero) (els : List R) (hd : Dist els) (hall : ∀ x, x ∈ els) (n : Nat)
  (hlen : els.length = n + 2) (hfer : ∀ x, x ≠ K.zero → pw K x (n + 1) = K.one)
  (h : Nat) (hn : n + 1 = 2 * h)

include hK h10 hfer hn in
/-- **x ≠ 0 ⇒ x^h = ±1.** -/
theorem euler_pm (x : R) (hx : x ≠ K.zero) : pw K x h = K.one ∨ pw K x h = K.neg K.one := by
  have e1 : K.mul (pw K x h) (pw K x h) = K.one := by
    rw [← LibEuler.pw_add_r, show h + h = n + 1 by rw [hn]; lib_nat, hfer x hx]
  have e : K.mul (K.add (pw K x h) (K.neg K.one)) (K.add (pw K x h) K.one) = K.zero := by
    have : K.mul (K.add (pw K x h) (K.neg K.one)) (K.add (pw K x h) K.one)
      = K.add (K.mul (pw K x h) (pw K x h)) (K.neg K.one) := by lib_ring
    rw [this, e1]; lib_ring
  cases hK _ _ e with
  | inl e2 =>
    left; have : pw K x h = K.add (K.add (pw K x h) (K.neg K.one)) K.one := by lib_ring
    rw [this, e2]; lib_ring
  | inr e2 =>
    right; have : pw K x h = K.add (K.add (pw K x h) K.one) (K.neg K.one) := by lib_ring
    rw [this, e2]; lib_ring

include hfer hn in
/-- **(y²)^h = 1** (y ≠ 0). -/
theorem euler_sq (y : R) (hy : y ≠ K.zero) : pw K (K.mul y y) h = K.one := by
  rw [LibCentralBinom2.pw_mul, ← LibEuler.pw_add_r, show h + h = n + 1 by rw [hn]; lib_nat, hfer y hy]

theorem units_ne {x : R} (hx : x ∈ units K els) : x ≠ K.zero := by
  have := (mem_filt hx).2
  intro e; rw [e, decide_eq_true rfl] at this; exact Bool.noConfusion this

include hK h10 hd hall hlen hfer hn in
/-- **x^h = 1 ⇒ x is a square.** -/
theorem euler_hard (x : R) (hx : pw K x h = K.one) : ∃ y, K.mul y y = x := by
  let U := units K els
  let H := go K [] U
  have hU : Dist U := dist_filt _ hd
  -- |U| ≤ 2|H|
  have hcov : ∀ u, u ∈ U → u ∈ H ++ H.map K.neg := by
    intro u hu
    cases go_cover K U [] hu with
    | inl h1 => exact mem_app_l _ h1
    | inr h1 =>
      have := LibFFInst.mem_map_of K.neg h1
      rw [show K.neg (K.neg u) = u by lib_ring] at this
      exact mem_app_r H this
  have hle := sub_len U (H ++ H.map K.neg) hU hcov
  rw [len_app, len_map, len_units K els hd hall n hlen, hn] at hle
  have hH : h ≤ H.length := by
    cases Nat.lt_or_ge H.length h with
    | inl hlt =>
      exfalso
      have : H.length + H.length < 2 * h := by
        rw [show 2 * h = h + h by lib_nat]; exact Nat.add_lt_add hlt hlt
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le this hle)
    | inr hge => exact hge
  -- list of squares
  have hS : Dist (H.map (sq K)) := go_sq K hK U [] hU (fun _ h => nomatch h) trivial
  have hroot : ∀ s, s ∈ H.map (sq K) → pw K s h = K.one := by
    intro s hs
    obtain ⟨y, hy, e⟩ := mem_map_inv (sq K) hs
    rw [← e]
    have hyU : y ∈ U := by
      cases go_sub K U [] hy with
      | inl h1 => exact nomatch h1
      | inr h1 => exact h1
    exact euler_sq K n hfer h hn y (units_ne K els hyU)
  cases hm : memB x (H.map (sq K)) with
  | true =>
    obtain ⟨y, _, e⟩ := mem_map_inv (sq K) (mem_of_memB hm)
    exact ⟨y, e⟩
  | false =>
    exfalso
    have hnot := not_mem_of_memB hm
    cases h with
    | zero => exact Nat.noConfusion hn
    | succ d =>
      have hD : Dist (x :: H.map (sq K)) := ⟨fun b hb e => hnot (e ▸ hb), hS⟩
      have := roots_le K hK d K.one h10 (x :: H.map (sq K)) hD (fun s hs => by
        cases hs with
        | head => exact hx
        | tail _ hs' => exact hroot s hs')
      have hl : (x :: H.map (sq K)).length = H.length + 1 := by
        show (H.map (sq K)).length + 1 = H.length + 1; rw [len_map]
      rw [hl] at this
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le hH) this)
end FF

end LibEulerFF

#print axioms LibEulerFF.go_cover
#print axioms LibEulerFF.go_sq
#print axioms LibEulerFF.euler_pm
#print axioms LibEulerFF.euler_sq
#print axioms LibEulerFF.euler_hard

#print axioms LibEulerFF.len_app
#print axioms LibEulerFF.len_map
#print axioms LibEulerFF.mem_map_inv
#print axioms LibEulerFF.mem_app_l
#print axioms LibEulerFF.mem_app_r
#print axioms LibEulerFF.mem_of_memB
#print axioms LibEulerFF.not_mem_of_memB
#print axioms LibEulerFF.go_sup
#print axioms LibEulerFF.go_sub
#print axioms LibEulerFF.sq_eq
#print axioms LibEulerFF.units_ne
