/-
  lang/SCBLamAll — SC_MAP step S11-B4c-2e: Λ is unique on the whole graded space under hard Lefschetz (after
  lang/SCBLamHL, homogeneous vectors). With the weight components π_e v (v on weight e, 0 elsewhere; pi_hom) and the
  partial sums S_k v (v on weights below k; S_0 v = 0, S_(k+1) v = S_k v + π_k v, sum_step, from
  ble a k = ble (a+1) k || beq a k, ble_split) every vector is S_(2N+1) v (sum_top). An additive operator respects
  sums (lin_add), so two weight −2 operators with the same [L, Λ] agree on every S_k v by induction, hence on every
  vector (lam_unique_all).
    beq_eq', ble_true', le_of_ble', ble_split, pi, Sk, pi_hom, sum_step, sum_top, lin_add, lam_unique_all
  Lean 4 core plus lang/SCBLamHL (lib_int, lib_nat); proofs by hand, no axioms.
-/
import lang.SCBLamHL

namespace SCBLamAll

open SCBLamHL

theorem beq_eq' : ∀ a b : Nat, Nat.beq a b = true → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | a + 1, b + 1, h => congrArg Nat.succ (beq_eq' a b h)

theorem ble_true' : ∀ a b : Nat, a ≤ b → Nat.ble a b = true
  | 0, _, _ => rfl
  | _ + 1, 0, h => nomatch h
  | a + 1, b + 1, h => ble_true' a b (Nat.le_of_succ_le_succ h)

theorem le_of_ble' : ∀ a b : Nat, Nat.ble a b = true → a ≤ b
  | 0, b, _ => Nat.zero_le b
  | _ + 1, 0, h => Bool.noConfusion h
  | a + 1, b + 1, h => Nat.succ_le_succ (le_of_ble' a b h)

/-- ble a k = ble (a + 1) k || beq a k. -/
theorem ble_split : ∀ a k : Nat, Nat.ble a k = (Nat.ble (a + 1) k || Nat.beq a k)
  | 0, k => by
    cases k with
    | zero => rfl
    | succ m => rfl
  | n + 1, k => by
    cases k with
    | zero => rfl
    | succ m => exact ble_split n m

/-- the weight-e component. -/
def pi {I : Type} (wt : I → Nat) (e : Nat) (v : I → Int) : I → Int := fun i => cond (Nat.beq (wt i) e) (v i) 0

/-- the part of weight below k. -/
def Sk {I : Type} (wt : I → Nat) (k : Nat) (v : I → Int) : I → Int := fun i => cond (Nat.ble (wt i + 1) k) (v i) 0

theorem pi_hom {I : Type} (wt : I → Nat) (e : Nat) (v : I → Int) : Hom wt e (pi wt e v) := fun i hi => by
  show cond (Nat.beq (wt i) e) (v i) 0 = 0
  cases hb : Nat.beq (wt i) e with
  | true => exact absurd (beq_eq' _ _ hb) hi
  | false => rfl

theorem sum_step {I : Type} (wt : I → Nat) (k : Nat) (v : I → Int) :
    PEq (Sk wt (k + 1) v) (fun i => Sk wt k v i + pi wt k v i) := fun i => by
  show cond (Nat.ble (wt i) k) (v i) 0 = cond (Nat.ble (wt i + 1) k) (v i) 0 + cond (Nat.beq (wt i) k) (v i) 0
  rw [ble_split (wt i) k]
  cases h1 : Nat.ble (wt i + 1) k with
  | true =>
    cases h2 : Nat.beq (wt i) k with
    | true =>
      have e1 := le_of_ble' _ _ h1
      rw [beq_eq' _ _ h2] at e1
      exact absurd e1 (Nat.lt_irrefl k)
    | false =>
      show v i = v i + 0
      lib_int
  | false =>
    cases h2 : Nat.beq (wt i) k with
    | true =>
      show v i = 0 + v i
      lib_int
    | false => rfl

theorem sum_top {I : Type} (wt : I → Nat) (M : Nat) (hbd : ∀ i, wt i ≤ M) (v : I → Int) :
    PEq v (Sk wt (M + 1) v) := fun i => by
  show v i = cond (Nat.ble (wt i + 1) (M + 1)) (v i) 0
  exact (congrArg (fun b => cond b (v i) 0) (ble_true' (wt i + 1) (M + 1) (Nat.succ_le_succ (hbd i)))).symm

theorem lin_add {I : Type} (F : (I → Int) → I → Int) (hF : Lin F) (a b : I → Int) (i : I) :
    F (fun j => a j + b j) i = F a i + F b i := by
  have e1 : PEq (fun j => a j + b j) (fun j => a j - (fun j' => (fun _ => (0 : Int)) j' - b j') j) := fun j => by
    show a j + b j = a j - (0 - b j)
    lib_int
  have hz : F (fun _ => (0 : Int)) i = 0 := zero_map F hF (fun _ => 0) (fun _ => rfl) i
  rw [hF.ext _ _ e1 i, hF.sub a _ i, hF.sub (fun _ => (0 : Int)) b i, hz]
  lib_int

/-- **Λ is unique on every vector under hard Lefschetz.** -/
theorem lam_unique_all {I : Type} (wt : I → Nat) (N : Nat) (hbd : ∀ i, wt i ≤ N + N)
    (L Λ1 Λ2 H : (I → Int) → I → Int)
    (hL : Lin L) (h1 : Lin Λ1) (h2 : Lin Λ2) (hLw : ∀ e (v : I → Int), Hom wt e v → Hom wt (e + 2) (L v))
    (hw1 : ∀ e (v : I → Int), Hom wt (e + 2) v → Hom wt e (Λ1 v))
    (hw2 : ∀ e (v : I → Int), Hom wt (e + 2) v → Hom wt e (Λ2 v))
    (h01 : ∀ v : I → Int, (Hom wt 0 v ∨ Hom wt 1 v) → Z (Λ1 v))
    (h02 : ∀ v : I → Int, (Hom wt 0 v ∨ Hom wt 1 v) → Z (Λ2 v))
    (hc1 : ∀ v i, L (Λ1 v) i - Λ1 (L v) i = H v i) (hc2 : ∀ v i, L (Λ2 v) i - Λ2 (L v) i = H v i)
    (inj : ∀ m k, m + k = N → ∀ v : I → Int, Hom wt m v → Z (it L k v) → Z v)
    (surj : ∀ m k, m + k = N → ∀ y : I → Int, Hom wt (m + k + k) y →
      Exists fun u : I → Int => Hom wt m u ∧ PEq (it L k u) y)
    (v : I → Int) : PEq (Λ1 v) (Λ2 v) := by
  have step : ∀ k, PEq (Λ1 (Sk wt k v)) (Λ2 (Sk wt k v)) := by
    intro k
    induction k with
    | zero =>
      intro i
      have z0 : Z (Sk wt 0 v) := fun j => by
        show cond (Nat.ble (wt j + 1) 0) (v j) 0 = 0
        rfl
      rw [zero_map Λ1 h1 _ z0 i, zero_map Λ2 h2 _ z0 i]
    | succ k ih =>
      intro i
      have hp := SCBLamHL.lam_unique_hl wt N hbd L Λ1 Λ2 H hL h1 h2 hLw hw1 hw2 h01 h02 hc1 hc2 inj surj k
        (pi wt k v) (pi_hom wt k v)
      rw [h1.ext _ _ (sum_step wt k v) i, h2.ext _ _ (sum_step wt k v) i, lin_add Λ1 h1 (Sk wt k v) (pi wt k v) i,
        lin_add Λ2 h2 (Sk wt k v) (pi wt k v) i, ih i, hp i]
  intro i
  rw [h1.ext _ _ (sum_top wt (N + N) hbd v) i, h2.ext _ _ (sum_top wt (N + N) hbd v) i]
  exact step (N + N + 1) i

end SCBLamAll

#print axioms SCBLamAll.beq_eq'
#print axioms SCBLamAll.ble_true'
#print axioms SCBLamAll.le_of_ble'
#print axioms SCBLamAll.ble_split
#print axioms SCBLamAll.pi
#print axioms SCBLamAll.Sk
#print axioms SCBLamAll.pi_hom
#print axioms SCBLamAll.sum_step
#print axioms SCBLamAll.sum_top
#print axioms SCBLamAll.lin_add
#print axioms SCBLamAll.lam_unique_all
