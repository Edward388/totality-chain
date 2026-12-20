/-
  lib/acc/AccProdBad.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, composite m, short seeds): circuit
  seeds as a product of per-layer seed lists. Layer l of Gl gets its own list V_l of seed tuples (from a field of its
  own prime); a circuit seed list takes one tuple from each (prodL' Vs). If layer l has at most c_l bad tuples
  (some gate of the layer bad) and 2 G c_l < |V_l| for G layers, then fewer than half of the circuit seed lists are bad
  (prod_maj), and every circuit seed list inherits per-layer properties (allP_prod).
    prodL', len_prod        the product list and its length
    LayBad, prod_bad        per-layer bad counts; 2 G · #bad ≤ |L| · #all (strict when L is nonempty)
    prod_maj                2 · #bad < #all
    PerL, allP_prod         per-layer properties pass to every circuit seed list
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSumSym

namespace LibAccProdBad
open LibAccSmallBias LibAccFqRounds LibAccUnionL LibAccUnion LibAccGoodMajor LibAccTopMajC LibAccLayerC LibAccShortSize
  LibAccGoodSeed LibAccTopMajS LibAccFqLayer

/-- one tuple from each layer list. -/
def prodL' : List (List (List (List Nat))) → List (List (List (List Nat)))
  | [] => [[]]
  | V :: Vs => bindL (fun τ => mapL (fun σ => τ :: σ) (prodL' Vs)) V

def cntL {α : Type} (V : List α) : Nat := sumS (fun _ => 1) V

def prodN : List (List (List (List Nat))) → Nat
  | [] => 1
  | V :: Vs => cntL V * prodN Vs

theorem len_prod : ∀ Vs, cntL (prodL' Vs) = prodN Vs
  | [] => rfl
  | V :: Vs => by
    show sumS (fun _ => 1) (bindL (fun τ => mapL (fun σ => τ :: σ) (prodL' Vs)) V) = cntL V * prodN Vs
    rw [sumS_bind]
    have e : ∀ τ : List (List Nat), sumS (fun _ => 1) (mapL (fun σ => τ :: σ) (prodL' Vs)) = 1 * prodN Vs := fun τ => by
      rw [sumS_map]; show cntL (prodL' Vs) = _; rw [len_prod Vs, Nat.one_mul]
    rw [sumS_congr e, sumS_mul]; rfl

/-- per-layer bad counts: layer l has at most c_l bad tuples and 2 G c_l < |V_l|. -/
def LayBad (v : List Bool) (G : Nat) : GL → List (List (List (List Nat))) → Prop
  | [], [] => True
  | [], _ :: _ => False
  | _ :: _, [] => False
  | (gs, k, _, _) :: Gl, V :: Vs =>
    (∃ c, sumS (fun τ => anyI (gbadL k (valsG v Gl) gs) τ) V ≤ c ∧ 2 * G * c < cntL V) ∧ LayBad v G Gl Vs

theorem prodN_pos : ∀ Vs, (∀ V, V ∈ Vs → 0 < cntL V) → 0 < prodN Vs
  | [], _ => Nat.zero_lt_one
  | V :: Vs, h => Nat.mul_pos (h V (List.Mem.head _)) (prodN_pos Vs (fun V' h' => h V' (List.Mem.tail _ h')))

theorem layBad_pos (v : List Bool) (G : Nat) : ∀ (Gl : GL) (Vs : List (List (List (List Nat)))), LayBad v G Gl Vs →
    ∀ V, V ∈ Vs → 0 < cntL V
  | [], [], _, _, h => nomatch h
  | [], _ :: _, h, _, _ => nomatch h
  | _ :: _, [], h, _, _ => nomatch h
  | (_, _, _, _) :: Gl, V :: Vs, ⟨⟨c, _, hc⟩, hL⟩, V', hm => by
    cases hm with
    | head => exact Nat.lt_of_le_of_lt (Nat.zero_le _) hc
    | tail _ h' => exact layBad_pos v G Gl Vs hL V' h'

/-- **Union bound over layers for product seeds.** -/
theorem prod_bad (v : List Bool) (G : Nat) : ∀ (Gl : GL) (Vs : List (List (List (List Nat)))), LayBad v G Gl Vs →
    2 * G * sumS (badS (lbs v Gl)) (prodL' Vs) ≤ Gl.length * prodN Vs
  | [], [], _ => by show 2 * G * (0 + 0) ≤ 0 * 1; rw [Nat.add_zero, Nat.mul_zero]; exact Nat.le_refl 0
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | (gs, k, n, t) :: Gl, V :: Vs, ⟨⟨c, hc1, hc2⟩, hL⟩ => by
    have ih := prod_bad v G Gl Vs hL
    show 2 * G * sumS (badS (lbs v ((gs, k, n, t) :: Gl))) (bindL (fun τ => mapL (fun σ => τ :: σ) (prodL' Vs)) V) ≤
      (Gl.length + 1) * (cntL V * prodN Vs)
    rw [sumS_bind]
    have h1 : ∀ τ, sumS (badS (lbs v ((gs, k, n, t) :: Gl))) (mapL (fun σ => τ :: σ) (prodL' Vs)) ≤
        anyI (gbadL k (valsG v Gl) gs) τ * prodN Vs + sumS (badS (lbs v Gl)) (prodL' Vs) := fun τ => by
      rw [sumS_map]
      show sumS (fun σ => orN (anyI (gbadL k (valsG v Gl) gs) τ) (badS (lbs v Gl) σ)) (prodL' Vs) ≤ _
      refine Nat.le_trans (sumS_le_add _ (fun _ => anyI (gbadL k (valsG v Gl) gs) τ) _ (fun σ => orN_le _ _) _) ?_
      rw [sumS_const]
      show cntL (prodL' Vs) * _ + _ ≤ _
      rw [len_prod, Nat.mul_comm]; exact Nat.le_refl _
    have h2 := sumS_le h1 V
    rw [union_bound.sumS_le_add_eq, sumS_mul, sumS_const] at h2
    generalize sumS (fun τ => anyI (gbadL k (valsG v Gl) gs) τ) V = A at hc1 h2
    generalize sumS (badS (lbs v Gl)) (prodL' Vs) = B at ih h2
    generalize sumS (fun a => sumS (badS (lbs v ((gs, k, n, t) :: Gl))) (mapL (fun σ => a :: σ) (prodL' Vs))) V = X at h2 ⊢
    have hNV : sumS (fun _ => 1) V = cntL V := rfl
    rw [hNV] at h2
    generalize cntL V = NV at h2 hc2 ⊢
    generalize prodN Vs = P at h2 ih ⊢
    generalize Gl.length = L at ih ⊢
    have a1 : 2 * G * X ≤ 2 * G * (A * P) + NV * (2 * G * B) := by
      refine Nat.le_trans (Nat.mul_le_mul_left _ h2) (Nat.le_of_eq ?_); lib_nat
    have a2 : 2 * G * (A * P) ≤ NV * P := by
      have := Nat.mul_le_mul_right P (Nat.le_trans (Nat.mul_le_mul_left (2 * G) hc1) (Nat.le_of_lt hc2))
      refine Nat.le_trans (Nat.le_of_eq ?_) this; lib_nat
    have a3 : NV * (2 * G * B) ≤ NV * (L * P) := Nat.mul_le_mul_left NV ih
    refine Nat.le_trans a1 (Nat.le_trans (Nat.add_le_add a2 a3) (Nat.le_of_eq ?_)); lib_nat

/-- the strict bound for a nonempty circuit. -/
theorem prod_bad_lt (v : List Bool) (G : Nat) (gs : List LG) (k n t : Nat) (Gl : GL) (V : List (List (List Nat)))
    (Vs : List (List (List (List Nat)))) (hc : ∃ c, sumS (fun τ => anyI (gbadL k (valsG v Gl) gs) τ) V ≤ c ∧ 2 * G * c < cntL V)
    (hL : LayBad v G Gl Vs) :
    2 * G * sumS (badS (lbs v ((gs, k, n, t) :: Gl))) (prodL' (V :: Vs)) < (Gl.length + 1) * prodN (V :: Vs) := by
  match hc with
  | ⟨c, hc1, hc2⟩ =>
    have ih := prod_bad v G Gl Vs hL
    have hP := prodN_pos Vs (layBad_pos v G Gl Vs hL)
    have ih := prod_bad v G Gl Vs hL
    show 2 * G * sumS (badS (lbs v ((gs, k, n, t) :: Gl))) (bindL (fun τ => mapL (fun σ => τ :: σ) (prodL' Vs)) V) <
      (Gl.length + 1) * (cntL V * prodN Vs)
    rw [sumS_bind]
    have h1 : ∀ τ, sumS (badS (lbs v ((gs, k, n, t) :: Gl))) (mapL (fun σ => τ :: σ) (prodL' Vs)) ≤
        anyI (gbadL k (valsG v Gl) gs) τ * prodN Vs + sumS (badS (lbs v Gl)) (prodL' Vs) := fun τ => by
      rw [sumS_map]
      show sumS (fun σ => orN (anyI (gbadL k (valsG v Gl) gs) τ) (badS (lbs v Gl) σ)) (prodL' Vs) ≤ _
      refine Nat.le_trans (sumS_le_add _ (fun _ => anyI (gbadL k (valsG v Gl) gs) τ) _ (fun σ => orN_le _ _) _) ?_
      rw [sumS_const]
      show cntL (prodL' Vs) * _ + _ ≤ _
      rw [len_prod, Nat.mul_comm]; exact Nat.le_refl _
    have h2 := sumS_le h1 V
    rw [union_bound.sumS_le_add_eq, sumS_mul, sumS_const] at h2
    generalize sumS (fun τ => anyI (gbadL k (valsG v Gl) gs) τ) V = A at hc1 h2
    generalize sumS (badS (lbs v Gl)) (prodL' Vs) = B at ih h2
    generalize sumS (fun a => sumS (badS (lbs v ((gs, k, n, t) :: Gl))) (mapL (fun σ => a :: σ) (prodL' Vs))) V = X at h2 ⊢
    have hNV : sumS (fun _ => 1) V = cntL V := rfl
    rw [hNV] at h2
    generalize cntL V = NV at h2 hc2 ⊢
    generalize prodN Vs = P at h2 ih hP ⊢
    generalize Gl.length = L at ih ⊢
    have a1 : 2 * G * X ≤ 2 * G * (A * P) + NV * (2 * G * B) := by
      refine Nat.le_trans (Nat.mul_le_mul_left _ h2) (Nat.le_of_eq ?_); lib_nat
    have a2 : 2 * G * (A * P) < NV * P := by
      have := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (2 * G) hc1) hc2) hP
      refine Nat.lt_of_le_of_lt (Nat.le_of_eq ?_) this; lib_nat
    have a3 : NV * (2 * G * B) ≤ NV * (L * P) := Nat.mul_le_mul_left NV ih
    refine Nat.lt_of_le_of_lt a1 (Nat.lt_of_lt_of_le (Nat.add_lt_add_of_lt_of_le a2 a3) (Nat.le_of_eq ?_)); lib_nat


/-- **Fewer than half of the product seed lists are bad.** -/
theorem prod_maj (v : List Bool) (Gl : GL) (Vs : List (List (List (List Nat)))) (hG : 1 ≤ Gl.length)
    (hL : LayBad v Gl.length Gl Vs) :
    2 * sumS (badS (lbs v Gl)) (prodL' Vs) < cntL (prodL' Vs) := by
  match Gl, Vs, hG, hL with
  | [], _, hG, _ => exact absurd hG (Nat.not_succ_le_zero 0)
  | _ :: _, [], _, hL => exact nomatch hL
  | (gs, k, n, t) :: Gl, V :: Vs, _, ⟨hc, hL⟩ =>
    have hb := prod_bad_lt v (Gl.length + 1) gs k n t Gl V Vs hc hL
    rw [len_prod]
    show 2 * sumS (badS (lbs v ((gs, k, n, t) :: Gl))) (prodL' (V :: Vs)) < prodN (V :: Vs)
    generalize sumS (badS (lbs v ((gs, k, n, t) :: Gl))) (prodL' (V :: Vs)) = B at hb ⊢
    generalize prodN (V :: Vs) = P at hb ⊢
    generalize Gl.length + 1 = G at hb
    cases Nat.lt_or_ge (2 * B) P with
    | inl h => exact h
    | inr h =>
      exfalso
      have a1 : G * P ≤ 2 * G * B := Nat.le_trans (Nat.mul_le_mul_left G h) (Nat.le_of_eq (by lib_nat))
      exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt a1 hb)

/-- per-layer properties of the seed tuples. -/
def PerL : List (List (List Nat) → Prop) → List (List (List (List Nat))) → Prop
  | [], [] => True
  | [], _ :: _ => False
  | _ :: _, [] => False
  | Q :: Qs, V :: Vs => AllP Q V ∧ PerL Qs Vs

/-- a seed list satisfies the per-layer properties. -/
def PerS : List (List (List Nat) → Prop) → List (List (List Nat)) → Prop
  | [], [] => True
  | [], _ :: _ => False
  | _ :: _, [] => False
  | Q :: Qs, τ :: σ => Q τ ∧ PerS Qs σ

theorem allP_bind {α β : Type} (P : β → Prop) (f : α → List β) : ∀ l : List α, (∀ a, AllP P (f a)) → AllP P (bindL f l)
  | [], _ => trivial
  | a :: l, h => by
    show AllP P (f a ++ bindL f l)
    exact allP_app P (f a) (bindL f l) (h a) (allP_bind P f l h)
where
  allP_app (P : β → Prop) : ∀ (l m : List β), AllP P l → AllP P m → AllP P (l ++ m)
    | [], _, _, hm => hm
    | _ :: l, m, ⟨h1, h2⟩, hm => ⟨h1, allP_app P l m h2 hm⟩

theorem allP_mapC {β : Type} (P : β → Prop) (Q : β → Prop) (f : β → β) (h : ∀ b, Q b → P (f b)) :
    ∀ l : List β, AllP Q l → AllP P (mapL f l)
  | [], _ => trivial
  | b :: l, ⟨h1, h2⟩ => ⟨h b h1, allP_mapC P Q f h l h2⟩

theorem allP_restrict {β : Type} (P : β → Prop) : ∀ (l : List β), AllP P l → ∀ (Q : β → Prop), (∀ b, P b → Q b) → AllP Q l
  | [], _, _, _ => trivial
  | b :: l, ⟨h1, h2⟩, Q, h => ⟨h b h1, allP_restrict P l h2 Q h⟩

theorem allP_cons (Q : List (List Nat) → Prop) (Qs : List (List (List Nat) → Prop)) (τ : List (List Nat)) (hτ : Q τ) :
    ∀ l, AllP (PerS Qs) l → AllP (PerS (Q :: Qs)) (mapL (fun σ => τ :: σ) l)
  | [], _ => trivial
  | _ :: l, ⟨h1, h2⟩ => ⟨⟨hτ, h1⟩, allP_cons Q Qs τ hτ l h2⟩

theorem allP_bindOn {β : Type} (Q : β → Prop) (P : List (List (List Nat)) → Prop) (f : β → List (List (List (List Nat)))) :
    ∀ l : List β, AllP Q l → (∀ b, Q b → AllP P (f b)) → AllP P (bindL f l)
  | [], _, _ => trivial
  | b :: l, ⟨h1, h2⟩, h => allP_bind.allP_app _ _ _ (h b h1) (allP_bindOn Q P f l h2 h)

/-- **Every product seed list has the per-layer properties.** -/
theorem allP_prod : ∀ (Qs : List (List (List Nat) → Prop)) (Vs : List (List (List (List Nat)))), PerL Qs Vs →
    AllP (PerS Qs) (prodL' Vs)
  | [], [], _ => ⟨trivial, trivial⟩
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | Q :: Qs, V :: Vs, ⟨hV, hR⟩ =>
    allP_bindOn Q _ _ V hV (fun τ hτ => allP_cons Q Qs τ hτ (prodL' Vs) (allP_prod Qs Vs hR))

end LibAccProdBad

#print axioms LibAccProdBad.len_prod
#print axioms LibAccProdBad.prodN_pos
#print axioms LibAccProdBad.layBad_pos
#print axioms LibAccProdBad.prod_bad
#print axioms LibAccProdBad.prod_bad_lt
#print axioms LibAccProdBad.prod_maj
#print axioms LibAccProdBad.allP_bind
#print axioms LibAccProdBad.allP_mapC
#print axioms LibAccProdBad.allP_restrict
#print axioms LibAccProdBad.allP_cons
#print axioms LibAccProdBad.allP_bindOn
#print axioms LibAccProdBad.allP_prod
