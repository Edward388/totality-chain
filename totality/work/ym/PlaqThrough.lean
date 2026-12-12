/-
  ym/PlaqThrough — T27, cycle 68 (link degree, step 3): plaquettes of one orientation through a fixed link.
  For a link (u, λ) and directions μ < ν, the plaquette (v, μ, ν) contains (u, λ) iff
      (v = u ∨ v + e_ν = u) ∧ μ = λ   or   (v = u ∨ v + e_μ = u) ∧ ν = λ      (hitB)
    cntL_or4      the count of a four-fold "or" is at most the sum of the four counts
    shift_inj     v ↦ v + e_m is injective
    through_le    on a list listing each vertex at most once: #{v : hitB} ≤ 2[μ = λ] + 2[ν = λ]
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.VertCnt

namespace PlaqThrough

open YMChain LatList LoopCert PlaqCert PlaqDot VertCnt

def hitB (u : List Nat) (lam μ ν : Nat) (v : List Nat) : Bool :=
  ((lbeq v u && (μ == lam)) || (lbeq (shiftC v ν) u && (μ == lam))) ||
  ((lbeq v u && (ν == lam)) || (lbeq (shiftC v μ) u && (ν == lam)))

theorem ind_or_le (a b : Bool) : (if (a || b) = true then 1 else 0) ≤ (if a = true then 1 else 0) + (if b = true then 1 else 0) := by
  cases a <;> cases b <;> first | exact Nat.le_refl _ | exact Nat.le_succ 1 | exact Nat.zero_le _

theorem cntL_or {A : Type} (p q : A → Bool) : ∀ l : List A, cntL (fun a => p a || q a) l ≤ cntL p l + cntL q l
  | [] => Nat.le_refl 0
  | a :: l => by
    show (if (p a || q a) = true then 1 else 0) + cntL (fun a => p a || q a) l ≤
      ((if p a = true then 1 else 0) + cntL p l) + ((if q a = true then 1 else 0) + cntL q l)
    have h := Nat.add_le_add (ind_or_le (p a) (q a)) (cntL_or p q l)
    have e : (if p a = true then 1 else 0) + (if q a = true then 1 else 0) + (cntL p l + cntL q l) =
        ((if p a = true then 1 else 0) + cntL p l) + ((if q a = true then 1 else 0) + cntL q l) := by
      generalize (if p a = true then 1 else 0) = x; generalize (if q a = true then 1 else 0) = y
      generalize cntL p l = z; generalize cntL q l = w; lib_nat
    rw [← e]; exact h

theorem shift_inj : ∀ (a b : List Nat) (m : Nat), shiftC a m = shiftC b m → a = b
  | [], [], _, _ => rfl
  | [], _ :: _, 0, h => nomatch h
  | [], _ :: _, _ + 1, h => nomatch h
  | _ :: _, [], 0, h => nomatch h
  | _ :: _, [], _ + 1, h => nomatch h
  | x :: a, y :: b, 0, h => by
    have h' : (x + 1) :: a = (y + 1) :: b := h
    rw [Nat.succ.inj (List.cons.inj h').1, (List.cons.inj h').2]
  | x :: a, y :: b, m + 1, h => by
    have h' : x :: shiftC a m = y :: shiftC b m := h
    rw [(List.cons.inj h').1, shift_inj a b m (List.cons.inj h').2]

/-- one term: #{v : f v = u ∧ c} ≤ [c] for injective f. -/
theorem term_le (f : List Nat → List Nat) (hf : ∀ a b, f a = f b → a = b) (u : List Nat) (c : Bool) (l : List (List Nat))
    (hd : ∀ w, cntL (fun v => lbeq v w) l ≤ 1) : cntL (fun v => lbeq (f v) u && c) l ≤ (if c = true then 1 else 0) := by
  cases c
  · exact Nat.le_of_eq (cntL_false _ (fun v => by cases lbeq (f v) u <;> rfl) l)
  · refine cnt_unique _ l hd (fun a b _ _ ha hb => hf a b ?_)
    have ea := lbeq_eq _ _ (AnimalTouch.and_l _ _ ha)
    have eb := lbeq_eq _ _ (AnimalTouch.and_l _ _ hb)
    rw [ea, eb]

/-- **Plaquettes (v, μ, ν) through the link (u, λ): at most 2[μ = λ] + 2[ν = λ].** -/
theorem through_le (u : List Nat) (lam μ ν : Nat) (l : List (List Nat)) (hd : ∀ w, cntL (fun v => lbeq v w) l ≤ 1) :
    cntL (hitB u lam μ ν) l ≤ ((if (μ == lam) = true then 1 else 0) + (if (μ == lam) = true then 1 else 0)) +
      ((if (ν == lam) = true then 1 else 0) + (if (ν == lam) = true then 1 else 0)) := by
  have h1 := cntL_or (fun v => (lbeq v u && (μ == lam)) || (lbeq (shiftC v ν) u && (μ == lam)))
    (fun v => (lbeq v u && (ν == lam)) || (lbeq (shiftC v μ) u && (ν == lam))) l
  have h2 := cntL_or (fun v => lbeq v u && (μ == lam)) (fun v => lbeq (shiftC v ν) u && (μ == lam)) l
  have h3 := cntL_or (fun v => lbeq v u && (ν == lam)) (fun v => lbeq (shiftC v μ) u && (ν == lam)) l
  have t1 := term_le (fun v => v) (fun a b e => e) u (μ == lam) l hd
  have t2 := term_le (fun v => shiftC v ν) (fun a b e => shift_inj a b ν e) u (μ == lam) l hd
  have t3 := term_le (fun v => v) (fun a b e => e) u (ν == lam) l hd
  have t4 := term_le (fun v => shiftC v μ) (fun a b e => shift_inj a b μ e) u (ν == lam) l hd
  exact Nat.le_trans h1 (Nat.add_le_add (Nat.le_trans h2 (Nat.add_le_add t1 t2)) (Nat.le_trans h3 (Nat.add_le_add t3 t4)))

end PlaqThrough

#print axioms PlaqThrough.hitB
#print axioms PlaqThrough.ind_or_le
#print axioms PlaqThrough.cntL_or
#print axioms PlaqThrough.shift_inj
#print axioms PlaqThrough.term_le
#print axioms PlaqThrough.through_le
