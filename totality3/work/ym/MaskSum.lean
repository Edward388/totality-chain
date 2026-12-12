/-
  ym/MaskSum — T45, cycle 28 (Lad1, ℤ₂, any dimension): sums over subsets as sums over masks, and the
  injection bound behind the connected-component factorisation S2c.

  A subset of a list of n plaquettes is a mask S ∈ bools n.
    sum_zero        Σ 0 = 0
    sel             Σ_{A ∈ bools n} [A = a] x = x                       (a of length n: each mask is listed once)
    orB, len_orB    pointwise union of masks
    inj_bound       if every mask S is the union of c S and d S (masks of length n), then for g, h ≥ 0
                      Σ_S g(c S) h(d S) ≤ (Σ_A g A) (Σ_B h B)
                    (S ↦ (c S, d S) is injective because S = c S ∪ d S)
    term, G_mask    the surface sum G n P of StrongZ2 is Σ_{S ∈ bools |P|} term n P S
  Next (cycle 29): c S = the plaquettes of S connected to the loop, d S = the rest; then
  G_W ≤ (Σ_{A connected to W, ∂A = W} t^|A|) · G_0, i.e. ⟨W⟩ ≤ Σ_{A connected to W} t^|A|, uniformly in the volume.

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.Decouple
import ym.ChangeVar2D

namespace MaskSum

open YMChain LinkIntegral GKS StrongZ2

variable {R : Type} (K : DetChain.CRing R)

theorem sum_zero {A : Type} : ∀ l : List A, sumK K (fun _ => K.zero) l = K.zero
  | [] => rfl
  | _ :: l => by show K.add K.zero (sumK K (fun _ => K.zero) l) = K.zero; rw [sum_zero l, K.zero_add]

theorem sumK_app {A : Type} (f : A → R) : ∀ l m : List A, sumK K f (l ++ m) = K.add (sumK K f l) (sumK K f m)
  | [], m => (K.zero_add _).symm
  | a :: l, m => by
    show K.add (f a) (sumK K f (l ++ m)) = K.add (K.add (f a) (sumK K f l)) (sumK K f m)
    rw [sumK_app f l m, K.add_assoc]

theorem sumK_map {A B : Type} (f : B → R) (g : A → B) : ∀ l : List A, sumK K f (l.map g) = sumK K (fun a => f (g a)) l
  | [] => rfl
  | a :: l => by
    show K.add (f (g a)) (sumK K f (l.map g)) = K.add (f (g a)) (sumK K (fun a => f (g a)) l)
    rw [sumK_map f g l]

theorem ip {α : Type} {c : Prop} [inst : Decidable c] (h : c) {a b : α} : (if c then a else b) = a := by
  cases inst with
  | isTrue _ => rfl
  | isFalse h' => exact absurd h h'
theorem ineg {α : Type} {c : Prop} [inst : Decidable c] (h : ¬c) {a b : α} : (if c then a else b) = b := by
  cases inst with
  | isTrue h' => exact absurd h' h
  | isFalse _ => rfl

theorem cons_eq_iff (b c : Bool) (x y : List Bool) : (b :: x = c :: y) ↔ (b = c ∧ x = y) :=
  ⟨fun h => ⟨List.head_eq_of_cons_eq h, List.tail_eq_of_cons_eq h⟩, fun h => by rw [h.1, h.2]⟩

/-- **Each mask is listed once.** -/
theorem sel (x : R) : ∀ (n : Nat) (a : List Bool), a.length = n →
    sumK K (fun A => if A = a then x else K.zero) (bools n) = x
  | 0, [], _ => by
    show K.add (if ([] : List Bool) = [] then x else K.zero) K.zero = x
    rw [ip rfl, DetChain.add_zero']
  | 0, _ :: _, h => absurd h Nat.noConfusion
  | _ + 1, [], h => absurd h Nat.noConfusion
  | n + 1, b :: a, h => by
    have ha : a.length = n := Nat.succ.inj h
    show sumK K (fun A => if A = b :: a then x else K.zero)
      ((bools n).map (List.cons true) ++ (bools n).map (List.cons false)) = x
    rw [sumK_app, sumK_map, sumK_map]
    cases b with
    | true =>
      have e1 : sumK K (fun A => if true :: A = true :: a then x else K.zero) (bools n) = x :=
        (sumK_ext K _ _ (fun A => by
          by_cases hA : A = a
          · rw [ip (by rw [hA]), ip hA]
          · rw [ineg (fun e => hA (List.tail_eq_of_cons_eq e)), ineg hA]) _).trans (sel x n a ha)
      have e2 : sumK K (fun A => if false :: A = true :: a then x else K.zero) (bools n) = K.zero :=
        (sumK_ext K _ _ (fun A => ineg (fun e => by cases List.head_eq_of_cons_eq e)) _).trans (sum_zero K _)
      rw [e1, e2, DetChain.add_zero']
    | false =>
      have e1 : sumK K (fun A => if false :: A = false :: a then x else K.zero) (bools n) = x :=
        (sumK_ext K _ _ (fun A => by
          by_cases hA : A = a
          · rw [ip (by rw [hA]), ip hA]
          · rw [ineg (fun e => hA (List.tail_eq_of_cons_eq e)), ineg hA]) _).trans (sel x n a ha)
      have e2 : sumK K (fun A => if true :: A = false :: a then x else K.zero) (bools n) = K.zero :=
        (sumK_ext K _ _ (fun A => ineg (fun e => by cases List.head_eq_of_cons_eq e)) _).trans (sum_zero K _)
      rw [e1, e2, K.zero_add]

theorem sumK_ext_mem {A : Type} (f g : A → R) : ∀ l : List A, (∀ a, memL a l → f a = g a) → sumK K f l = sumK K g l
  | [], _ => rfl
  | a :: l, h => by
    show K.add (f a) (sumK K f l) = K.add (g a) (sumK K g l)
    rw [h a (Or.inl rfl), sumK_ext_mem f g l (fun b hb => h b (Or.inr hb))]

def orB : List Bool → List Bool → List Bool
  | [], _ => []
  | _ :: _, [] => []
  | a :: x, b :: y => (a || b) :: orB x y

theorem len_orB : ∀ (n : Nat) (x y : List Bool), x.length = n → y.length = n → (orB x y).length = n
  | 0, [], _, _, _ => rfl
  | 0, _ :: _, _, h, _ => absurd h Nat.noConfusion
  | _ + 1, [], _, h, _ => absurd h Nat.noConfusion
  | _ + 1, _ :: _, [], _, h => absurd h Nat.noConfusion
  | n + 1, _ :: x, _ :: y, hx, hy => congrArg Nat.succ (len_orB n x y (Nat.succ.inj hx) (Nat.succ.inj hy))

variable (O : ORing K)

theorem sumK_le {A : Type} (f g : A → R) : ∀ l : List A, (∀ a, memL a l → O.le (f a) (g a)) →
    O.le (sumK K f l) (sumK K g l)
  | [], _ => O.le_refl _
  | a :: l, h => O.add_le_add _ _ _ _ (h a (Or.inl rfl)) (sumK_le f g l (fun b hb => h b (Or.inr hb)))

/-- **Injection bound.** -/
theorem inj_bound (n : Nat) (c d : List Bool → List Bool) (g h : List Bool → R)
    (hc : ∀ S, S.length = n → (c S).length = n) (hd : ∀ S, S.length = n → (d S).length = n)
    (hu : ∀ S, S.length = n → S = orB (c S) (d S))
    (hg : ∀ A, O.le K.zero (g A)) (hh : ∀ B, O.le K.zero (h B)) :
    O.le (sumK K (fun S => K.mul (g (c S)) (h (d S))) (bools n))
      (K.mul (sumK K g (bools n)) (sumK K h (bools n))) := by
  have hmem := ChangeVar2D.mem_bools_len n
  -- write each term as a double selection
  have e1 : sumK K (fun S => K.mul (g (c S)) (h (d S))) (bools n)
      = sumK K (fun S => sumK K (fun A => sumK K (fun B =>
          if A = c S then (if B = d S then K.mul (g A) (h B) else K.zero) else K.zero) (bools n)) (bools n)) (bools n) := by
    refine sumK_ext_mem K _ _ (bools n) (fun S hS => ?_)
    have hS' := hmem S hS
    have i1 : ∀ A, sumK K (fun B => if A = c S then (if B = d S then K.mul (g A) (h B) else K.zero) else K.zero) (bools n)
        = (if A = c S then K.mul (g A) (h (d S)) else K.zero) := by
      intro A
      by_cases hA : A = c S
      · rw [ip hA, ← sel K (K.mul (g A) (h (d S))) n (d S) (hd S hS')]
        exact sumK_ext K _ _ (fun B => by
          rw [ip hA]
          by_cases hB : B = d S
          · rw [ip hB, ip hB, hB]
          · rw [ineg hB, ineg hB]) _
      · rw [ineg hA]
        exact (sumK_ext K _ _ (fun B => ineg hA) _).trans (sum_zero K _)
    rw [sumK_ext K _ _ i1, ← sel K (K.mul (g (c S)) (h (d S))) n (c S) (hc S hS')]
    exact sumK_ext K _ _ (fun A => by
      by_cases hA : A = c S
      · rw [ip hA, ip hA, hA]
      · rw [ineg hA, ineg hA]) _
  rw [e1, sumK_swap]
  -- inner Σ_S ≤ g A h B
  have e2 : K.mul (sumK K g (bools n)) (sumK K h (bools n))
      = sumK K (fun A => sumK K (fun B => K.mul (g A) (h B)) (bools n)) (bools n) := by
    rw [sumK_mul]
    exact sumK_ext K _ _ (fun A => mul_sumK K _ _ _) _
  rw [e2]
  refine sumK_le K O _ _ (bools n) (fun A hA => ?_)
  rw [sumK_swap]
  refine sumK_le K O _ _ (bools n) (fun B hB => ?_)
  have hAB := len_orB n A B (hmem A hA) (hmem B hB)
  refine O.le_trans _ _ _ (sumK_le K O _ (fun S => if S = orB A B then K.mul (g A) (h B) else K.zero) (bools n)
    (fun S hS => ?_)) (by rw [sel K (K.mul (g A) (h B)) n (orB A B) hAB]; exact O.le_refl _)
  by_cases h1 : A = c S
  · by_cases h2 : B = d S
    · rw [ip h1, ip h2, ip (by rw [h1, h2]; exact hu S (hmem S hS))]
      exact O.le_refl _
    · rw [ip h1, ineg h2]
      by_cases h3 : S = orB A B
      · rw [ip h3]; exact O.mul_nonneg _ _ (hg A) (hh B)
      · rw [ineg h3]; exact O.le_refl _
  · rw [ineg h1]
    by_cases h3 : S = orB A B
    · rw [ip h3]; exact O.mul_nonneg _ _ (hg A) (hh B)
    · rw [ineg h3]; exact O.le_refl _

/-- The weight of one plaquette subset. -/
def term (t : R) : List Nat → List (List Nat) → List Bool → R
  | n, [], _ => if evenAll n = true then K.one else K.zero
  | n, q :: P, true :: S => K.mul t (term t (zadd n q) P S)
  | n, _ :: P, false :: S => term t n P S
  | _, _ :: _, [] => K.zero

/-- **The surface sum is a sum over masks.** -/
theorem G_mask (t : R) : ∀ (P : List (List Nat)) (n : List Nat), G K t n P = sumK K (term K t n P) (bools P.length)
  | [], n => by
    show (if evenAll n = true then K.one else K.zero) = K.add (if evenAll n = true then K.one else K.zero) K.zero
    rw [DetChain.add_zero']
  | q :: P, n => by
    show K.add (G K t n P) (K.mul t (G K t (zadd n q) P))
      = sumK K (term K t n (q :: P)) ((bools P.length).map (List.cons true) ++ (bools P.length).map (List.cons false))
    rw [sumK_app, sumK_map, sumK_map, G_mask t P n, G_mask t P (zadd n q), mul_sumK, K.add_comm]
    rfl

end MaskSum

#print axioms MaskSum.sum_zero
#print axioms MaskSum.sel
#print axioms MaskSum.len_orB
#print axioms MaskSum.sumK_le
#print axioms MaskSum.inj_bound
#print axioms MaskSum.G_mask
