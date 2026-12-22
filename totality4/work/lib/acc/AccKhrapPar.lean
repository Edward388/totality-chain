/-
  lib/acc/AccKhrapPar.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), 5' round 182 (wall W35, attack W35b):
  Khrapchenko's bound applied to parity. Points are bit lists; P n q lists the vectors of length n with parity q
  (doubling recursion), dif counts differing positions (length mismatch counts too), and the edge relation joins two
  vectors of the same length at distance 1. Every odd vector has exactly n+1 even neighbours (one_cnt), a vector has at
  most one neighbour across at a given position (hb_cnt), so khrap gives ((n+1)·2^n)^2 ≤ L·2^n·2^n, that is
  (n+1)^2 ≤ L(F) for any De Morgan formula computing parity of n+1 variables (khrap_par) — the optimal quadratic bound.
    gt, pv, dif, P, ed, cnt_app, cnt_map, allL_app, allL_map, cnt_false, b2n_le, and_f, bne_self, bne_comm, beq_self,
    dif_zero, dif_comm, memP, sz_P, zero_cnt, comb1, comb2, one_cnt, cross_zero, hb_cnt, hb_P, ha_P, sm_const, khrap_par
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccKhrap

namespace LibAccKhrapPar
open LibAccSubbot LibAccSubbotDepth LibAccKhrap

def gt : List Bool → Nat → Bool
  | [], _ => false
  | a :: x, j => match j with
    | 0 => a
    | i + 1 => gt x i

def pv : List Bool → Bool
  | [] => false
  | a :: x => bne a (pv x)

def dif : List Bool → List Bool → Nat
  | [], y => y.length
  | a :: x, y => match y with
    | [] => x.length + 1
    | b :: y' => dif x y' + b2n (bne a b)

def P : Nat → Bool → List (List Bool)
  | 0, q => match q with
    | false => [[]]
    | true => []
  | n + 1, q => (P n q).map (List.cons false) ++ (P n (!q)).map (List.cons true)

def ed (x y : List Bool) : Bool := Nat.beq (dif x y) 1 && Nat.beq x.length y.length

theorem cnt_app {V : Type} (p : V → Bool) : ∀ L1 L2 : List V, cnt p (L1 ++ L2) = cnt p L1 + cnt p L2
  | [], L2 => (Nat.zero_add _).symm
  | y :: L1, L2 => by
    show b2n (p y) + cnt p (L1 ++ L2) = b2n (p y) + cnt p L1 + cnt p L2
    rw [cnt_app p L1 L2, Nat.add_assoc]

theorem cnt_map {V W : Type} (p : W → Bool) (g : V → W) : ∀ L : List V, cnt p (L.map g) = cnt (fun y => p (g y)) L
  | [] => rfl
  | y :: L => by
    show b2n (p (g y)) + cnt p (L.map g) = b2n (p (g y)) + cnt (fun y => p (g y)) L
    rw [cnt_map p g L]

theorem allL_app {V : Type} (Q : V → Prop) : ∀ L1 L2 : List V, allL Q L1 → allL Q L2 → allL Q (L1 ++ L2)
  | [], _, _, h2 => h2
  | _ :: L1, L2, h1, h2 => ⟨h1.1, allL_app Q L1 L2 h1.2 h2⟩

theorem allL_map {V W : Type} (Q : W → Prop) (g : V → W) : ∀ L : List V, allL (fun y => Q (g y)) L → allL Q (L.map g)
  | [], _ => trivial
  | _ :: L, h => ⟨h.1, allL_map Q g L h.2⟩

theorem cnt_false {V : Type} : ∀ L : List V, cnt (fun _ => false) L = 0
  | [] => rfl
  | _ :: L => by
    show 0 + cnt (fun _ => false) L = 0
    rw [cnt_false L]

theorem b2n_le : ∀ b : Bool, b2n b ≤ 1
  | true => Nat.le_refl 1
  | false => Nat.zero_le 1

theorem and_f : ∀ b : Bool, (b && false) = false
  | true => rfl
  | false => rfl

theorem bne_self : ∀ b : Bool, bne b b = false
  | true => rfl
  | false => rfl

theorem bne_comm : ∀ a b : Bool, bne a b = bne b a
  | true, true => rfl
  | true, false => rfl
  | false, true => rfl
  | false, false => rfl

theorem beq_self : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => beq_self n

theorem dif_zero : ∀ x y : List Bool, Nat.beq (dif x y) 0 = true → x = y
  | [], [], _ => rfl
  | [], _ :: _, h => Bool.noConfusion h
  | _ :: _, [], h => Bool.noConfusion h
  | a :: x, b :: y, h => by
    have h' : Nat.beq (dif x y + b2n (bne a b)) 0 = true := h
    match a, b, h' with
    | true, true, h' => rw [dif_zero x y h']
    | false, false, h' => rw [dif_zero x y h']
    | true, false, h' => exact Bool.noConfusion h'
    | false, true, h' => exact Bool.noConfusion h'

theorem dif_comm : ∀ x y : List Bool, dif x y = dif y x
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: x, b :: y => by
    show dif x y + b2n (bne a b) = dif y x + b2n (bne b a)
    rw [dif_comm x y, bne_comm a b]

theorem memP : ∀ (n : Nat) (q : Bool), allL (fun y => y.length = n ∧ pv y = q) (P n q)
  | 0, false => ⟨⟨rfl, rfl⟩, trivial⟩
  | 0, true => trivial
  | n + 1, q => by
    refine allL_app _ _ _ (allL_map _ _ _ (allL_mono _ _ (fun y h => ⟨?_, ?_⟩) _ (memP n q)))
      (allL_map _ _ _ (allL_mono _ _ (fun y h => ⟨?_, ?_⟩) _ (memP n (!q))))
    · show y.length + 1 = n + 1
      rw [h.1]
    · show bne false (pv y) = q
      rw [h.2]
      cases q
      · rfl
      · rfl
    · show y.length + 1 = n + 1
      rw [h.1]
    · show bne true (pv y) = q
      rw [h.2]
      cases q
      · rfl
      · rfl

theorem sz_P : ∀ (n : Nat) (q : Bool), sz (P (n + 1) q) = 2 ^ n
  | 0, false => rfl
  | 0, true => rfl
  | n + 1, q => by
    show cnt (fun _ => true) ((P (n + 1) q).map (List.cons false) ++ (P (n + 1) (!q)).map (List.cons true)) = 2 ^ n * 2
    rw [cnt_app, cnt_map, cnt_map]
    have h1 := sz_P n q
    have h2 := sz_P n (!q)
    show sz (P (n + 1) q) + sz (P (n + 1) (!q)) = 2 ^ n * 2
    rw [h1, h2]
    generalize 2 ^ n = t
    lib_nat

theorem zero_cnt : ∀ (x : List Bool) (q : Bool), cnt (fun y => Nat.beq (dif x y) 0) (P x.length q) = b2n (pv x == q)
  | [], false => rfl
  | [], true => rfl
  | a :: x, q => by
    show cnt (fun y => Nat.beq (dif (a :: x) y) 0)
      ((P x.length q).map (List.cons false) ++ (P x.length (!q)).map (List.cons true)) = b2n (bne a (pv x) == q)
    rw [cnt_app, cnt_map, cnt_map]
    match a with
    | false =>
      show cnt (fun y => Nat.beq (dif x y) 0) (P x.length q) + cnt (fun _ => false) (P x.length (!q)) = _
      rw [zero_cnt x q, cnt_false, Nat.add_zero]
      cases pv x <;> cases q <;> rfl
    | true =>
      show cnt (fun _ => false) (P x.length q) + cnt (fun y => Nat.beq (dif x y) 0) (P x.length (!q)) = _
      rw [zero_cnt x (!q), cnt_false, Nat.zero_add]
      cases pv x <;> cases q <;> rfl

theorem comb1 (u q : Bool) (n : Nat) : b2n (bne u q) * n + b2n (u == !q) = b2n (bne (bne false u) q) * (n + 1) := by
  cases u <;> cases q
  · show 0 * n + 0 = 0 * (n + 1)
    lib_nat
  · show 1 * n + 1 = 1 * (n + 1)
    lib_nat
  · show 1 * n + 1 = 1 * (n + 1)
    lib_nat
  · show 0 * n + 0 = 0 * (n + 1)
    lib_nat

theorem comb2 (u q : Bool) (n : Nat) : b2n (u == q) + b2n (bne u (!q)) * n = b2n (bne (bne true u) q) * (n + 1) := by
  cases u <;> cases q
  · show 1 + 1 * n = 1 * (n + 1)
    lib_nat
  · show 0 + 0 * n = 0 * (n + 1)
    lib_nat
  · show 0 + 0 * n = 0 * (n + 1)
    lib_nat
  · show 1 + 1 * n = 1 * (n + 1)
    lib_nat

theorem one_cnt : ∀ (x : List Bool) (q : Bool), cnt (fun y => Nat.beq (dif x y) 1) (P x.length q) = b2n (bne (pv x) q) * x.length
  | [], false => rfl
  | [], true => rfl
  | a :: x, q => by
    show cnt (fun y => Nat.beq (dif (a :: x) y) 1)
      ((P x.length q).map (List.cons false) ++ (P x.length (!q)).map (List.cons true)) = b2n (bne (bne a (pv x)) q) * (x.length + 1)
    rw [cnt_app, cnt_map, cnt_map]
    match a with
    | false =>
      show cnt (fun y => Nat.beq (dif x y) 1) (P x.length q) + cnt (fun y => Nat.beq (dif x y) 0) (P x.length (!q)) = _
      rw [one_cnt x q, zero_cnt x (!q)]
      exact comb1 (pv x) q x.length
    | true =>
      show cnt (fun y => Nat.beq (dif x y) 0) (P x.length q) + cnt (fun y => Nat.beq (dif x y) 1) (P x.length (!q)) = _
      rw [zero_cnt x q, one_cnt x (!q)]
      exact comb2 (pv x) q x.length

theorem cross_zero (x : List Bool) (i : Nat) (L : List (List Bool)) :
    cnt (fun y => Nat.beq (dif x y) 0 && bne (gt x i) (gt y i)) L = 0 := by
  rw [cnt_congr (fun _ => True) _ (fun _ => false) (fun y _ => ?_) L (allT L), cnt_false]
  match hb : Nat.beq (dif x y) 0 with
  | false => rfl
  | true =>
    show bne (gt x i) (gt y i) = false
    rw [dif_zero x y hb, bne_self]

theorem hb_cnt : ∀ (x : List Bool) (j : Nat) (q : Bool),
    cnt (fun y => Nat.beq (dif x y) 1 && bne (gt x j) (gt y j)) (P x.length q) ≤ 1
  | [], _, false => by
    show b2n _ + 0 ≤ 1
    rw [Nat.add_zero]
    exact b2n_le _
  | [], _, true => Nat.zero_le 1
  | a :: x, j, q => by
    show cnt (fun y => Nat.beq (dif (a :: x) y) 1 && bne (gt (a :: x) j) (gt y j))
      ((P x.length q).map (List.cons false) ++ (P x.length (!q)).map (List.cons true)) ≤ 1
    rw [cnt_app, cnt_map, cnt_map]
    match a, j with
    | false, 0 =>
      show cnt (fun y => Nat.beq (dif x y) 1 && false) (P x.length q) +
        cnt (fun y => Nat.beq (dif x y) 0 && true) (P x.length (!q)) ≤ 1
      rw [cnt_congr (fun _ => True) _ (fun _ => false) (fun y _ => and_f _) _ (allT _), cnt_false, Nat.zero_add,
        cnt_congr (fun _ => True) _ (fun y => Nat.beq (dif x y) 0) (fun y _ => and_t _) _ (allT _), zero_cnt]
      exact b2n_le _
    | true, 0 =>
      show cnt (fun y => Nat.beq (dif x y) 0 && true) (P x.length q) +
        cnt (fun y => Nat.beq (dif x y) 1 && false) (P x.length (!q)) ≤ 1
      rw [cnt_congr (fun _ => True) _ (fun _ => false) (fun y _ => and_f _) (P x.length (!q)) (allT _), cnt_false, Nat.add_zero,
        cnt_congr (fun _ => True) _ (fun y => Nat.beq (dif x y) 0) (fun y _ => and_t _) _ (allT _), zero_cnt]
      exact b2n_le _
    | false, i + 1 =>
      show cnt (fun y => Nat.beq (dif x y) 1 && bne (gt x i) (gt y i)) (P x.length q) +
        cnt (fun y => Nat.beq (dif x y) 0 && bne (gt x i) (gt y i)) (P x.length (!q)) ≤ 1
      rw [cross_zero, Nat.add_zero]
      exact hb_cnt x i q
    | true, i + 1 =>
      show cnt (fun y => Nat.beq (dif x y) 0 && bne (gt x i) (gt y i)) (P x.length q) +
        cnt (fun y => Nat.beq (dif x y) 1 && bne (gt x i) (gt y i)) (P x.length (!q)) ≤ 1
      rw [cross_zero, Nat.zero_add]
      exact hb_cnt x i (!q)

theorem hb_P (n : Nat) (q : Bool) : HB gt ed (P n q) := fun x j => by
  match hl : Nat.beq x.length n with
  | true =>
    have hx : x.length = n := Nat.eq_of_beq_eq_true hl
    rw [cnt_congr (fun y => y.length = n ∧ pv y = q) _ (fun y => Nat.beq (dif x y) 1 && bne (gt x j) (gt y j))
      (fun y hy => by
        show (Nat.beq (dif x y) 1 && Nat.beq x.length y.length && bne (gt x j) (gt y j)) = _
        rw [hx, hy.1, beq_self, and_t]) _ (memP n q), ← hx]
    exact hb_cnt x j q
  | false =>
    rw [cnt_congr (fun y => y.length = n ∧ pv y = q) _ (fun _ => false)
      (fun y hy => by
        show (Nat.beq (dif x y) 1 && Nat.beq x.length y.length && bne (gt x j) (gt y j)) = false
        rw [hy.1, hl, and_f]
        rfl) _ (memP n q), cnt_false]
    exact Nat.zero_le 1

theorem ha_P (n : Nat) (q : Bool) : HA gt ed (P n q) := fun y j => by
  have h := hb_P n q y j
  refine Nat.le_trans (Nat.le_of_eq ?_) h
  refine cnt_congr (fun _ => True) _ _ (fun x _ => ?_) _ (allT _)
  show (Nat.beq (dif x y) 1 && Nat.beq x.length y.length && bne (gt x j) (gt y j)) =
    (Nat.beq (dif y x) 1 && Nat.beq y.length x.length && bne (gt y j) (gt x j))
  rw [dif_comm x y, bne_comm (gt x j)]
  match h1 : Nat.beq x.length y.length, h2 : Nat.beq y.length x.length with
  | true, true => rfl
  | false, false => rfl
  | true, false =>
    rw [Nat.eq_of_beq_eq_true h1, beq_self] at h2
    exact Bool.noConfusion h2
  | false, true =>
    rw [Nat.eq_of_beq_eq_true h2, beq_self] at h1
    exact Bool.noConfusion h1

theorem sm_const {V : Type} (c : Nat) : ∀ A : List V, sm (fun _ => c) A = c * sz A
  | [] => rfl
  | _ :: A => by
    show c + sm (fun _ => c) A = c * (1 + sz A)
    rw [sm_const c A]
    generalize sz A = s
    lib_nat

/-- **Khrapchenko for parity**: a De Morgan formula for parity of n+1 variables has at least (n+1)^2 leaves. -/
theorem khrap_par (n : Nat) (F : BF) (hF : ∀ v : List Bool, v.length = n + 1 → ev (gt v) F = pv v) :
    (n + 1) * (n + 1) ≤ lv F := by
  have hA : allL (fun x => ev (gt x) F = true) (P (n + 1) true) :=
    allL_mono _ _ (fun x h => (hF x h.1).trans h.2) _ (memP (n + 1) true)
  have hB : allL (fun y => ev (gt y) F = false) (P (n + 1) false) :=
    allL_mono _ _ (fun y h => (hF y h.1).trans h.2) _ (memP (n + 1) false)
  have hk := khrap gt ed F _ _ hA hB (ha_P (n + 1) true) (hb_P (n + 1) false)
  have hE : EE ed (P (n + 1) true) (P (n + 1) false) = (n + 1) * 2 ^ n := by
    show sm (fun x => cnt (ed x) (P (n + 1) false)) (P (n + 1) true) = _
    rw [sm_congr (fun y => y.length = n + 1 ∧ pv y = true) _ (fun _ => n + 1) (fun x hx => by
      rw [cnt_congr (fun y => y.length = n + 1 ∧ pv y = false) _ (fun y => Nat.beq (dif x y) 1) (fun y hy => by
        show (Nat.beq (dif x y) 1 && Nat.beq x.length y.length) = _
        rw [hx.1, hy.1, beq_self, and_t]) _ (memP (n + 1) false), ← hx.1, one_cnt, hx.2, hx.1]
      exact Nat.one_mul _) _ (memP (n + 1) true), sm_const, sz_P]
  rw [hE, sz_P, sz_P] at hk
  have hp : 0 < 2 ^ n * 2 ^ n := Nat.mul_pos (pow_pos2 n) (pow_pos2 n)
  refine Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans hk (Nat.le_of_eq ?_))) hp
  · generalize 2 ^ n = t
    lib_nat
  · generalize 2 ^ n * 2 ^ n = t
    lib_nat

end LibAccKhrapPar

#print axioms LibAccKhrapPar.cnt_app
#print axioms LibAccKhrapPar.cnt_map
#print axioms LibAccKhrapPar.allL_app
#print axioms LibAccKhrapPar.allL_map
#print axioms LibAccKhrapPar.cnt_false
#print axioms LibAccKhrapPar.b2n_le
#print axioms LibAccKhrapPar.and_f
#print axioms LibAccKhrapPar.bne_self
#print axioms LibAccKhrapPar.bne_comm
#print axioms LibAccKhrapPar.beq_self
#print axioms LibAccKhrapPar.dif_zero
#print axioms LibAccKhrapPar.dif_comm
#print axioms LibAccKhrapPar.memP
#print axioms LibAccKhrapPar.sz_P
#print axioms LibAccKhrapPar.zero_cnt
#print axioms LibAccKhrapPar.comb1
#print axioms LibAccKhrapPar.comb2
#print axioms LibAccKhrapPar.one_cnt
#print axioms LibAccKhrapPar.cross_zero
#print axioms LibAccKhrapPar.hb_cnt
#print axioms LibAccKhrapPar.hb_P
#print axioms LibAccKhrapPar.ha_P
#print axioms LibAccKhrapPar.sm_const
#print axioms LibAccKhrapPar.khrap_par
