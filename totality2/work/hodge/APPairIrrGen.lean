/-
  hodge/APPairIrrGen.lean — T41 cycle 276 (goal G19): AP(m/4) + (m/2 + 4, m − 8) is irreducible for every m = 4q ≥ 32,
  symbolically in q, by reflection: with q = 8 + r the six entries are α_i + β_i r, and every splitting fails the Hodge
  condition already at t = 1 (a linear identity in r with incompatible coefficients, checked by rfl on the α, β).

  Lean 4 core plus hodge/GcdHand (gcd_go, GH, GF), hodge/HalfGeneral (all_imp), hodge/ModHand (mod_lt'),
  hodge/APPair (all_and), hodge/Reach49Defs (all_map), lib/NatNorm.
    range_succ'       List.range (n+1) = List.range n ++ [n]                       (hand)
    gcd_one           Nat.gcd 1 m = 1                                              (fuel recursion)
    units_one         a predicate true on all units of n+2 is true at t = 1
    bal_t1            bal m A ⇒ 2·Σ⟨A⟩ = |A|·m  (t = 1)
    splits_map        splits (map g l) = map (map g × map g) (splits l)
    lin_bal_false     check on the coefficients ⇒ bal (m₀ + m₁r) (S.map ev) = false
    fam1_indec        indec (32 + 4r) [1, 9+r, 17+2r, 25+3r, 20+2r, 24+4r]   for every r
    fam1_indec_q      the same in q: indec (4q) [1, 1+q, 1+2q, 1+3q, 2q+4, b] for q ≥ 8, 8 + b = 4q
-/
import hodge.APPair1
import lib.NatNorm
import hodge.Reach49Defs

namespace APPairIrrGen
open ModHand HalfGeneral Indecomp GcdHand

theorem loop_acc : ∀ (n : Nat) (acc : List Nat), List.range.loop n acc = List.range.loop n [] ++ acc
  | 0, acc => rfl
  | n + 1, acc => by
    show List.range.loop n (n :: acc) = List.range.loop n [n] ++ acc
    rw [loop_acc n (n :: acc), loop_acc n [n]]
    exact app_assoc (List.range.loop n []) [n] acc
where
  app_assoc : ∀ (a : List Nat) (b c : List Nat), a ++ (b ++ c) = (a ++ b) ++ c := by
    intro a; induction a with
    | nil => intro b c; rfl
    | cons x a ih => intro b c; show x :: (a ++ (b ++ c)) = x :: ((a ++ b) ++ c); rw [ih]

theorem range_succ' (n : Nat) : List.range (n + 1) = List.range n ++ [n] := loop_acc n [n]

theorem filter_append' {α : Type} (p : α → Bool) : ∀ l1 l2 : List α, (l1 ++ l2).filter p = l1.filter p ++ l2.filter p
  | [], _ => rfl
  | x :: l1, l2 => by
    cases h : p x with
    | false =>
      show (match p x with | true => x :: (l1 ++ l2).filter p | false => (l1 ++ l2).filter p)
        = (match p x with | true => x :: l1.filter p | false => l1.filter p) ++ l2.filter p
      rw [h]; exact filter_append' p l1 l2
    | true =>
      show (match p x with | true => x :: (l1 ++ l2).filter p | false => (l1 ++ l2).filter p)
        = (match p x with | true => x :: l1.filter p | false => l1.filter p) ++ l2.filter p
      rw [h, filter_append' p l1 l2]; rfl

theorem all_append' {α : Type} (p : α → Bool) : ∀ l1 l2 : List α, (l1 ++ l2).all p = true → l1.all p = true
  | [], _, _ => rfl
  | x :: l1, l2, h => by
    have h' : (p x && (l1 ++ l2).all p) = true := h
    cases a : p x with
    | false => rw [a] at h'; exact Bool.noConfusion h'
    | true =>
      rw [a] at h'
      show (p x && l1.all p) = true
      rw [a, all_append' p l1 l2 h']; rfl

theorem units_one_gen (p g : Nat → Bool) (hp : p 1 = true) :
    ∀ n, ((List.range (n + 2)).filter p).all g = true → g 1 = true
  | 0, h => by
    have h' : ([0, 1].filter p).all g = true := h
    cases a : p 0 with
    | false =>
      have e : [0, 1].filter p = [1] := by
        show (match p 0 with | true => 0 :: [1].filter p | false => [1].filter p) = [1]
        rw [a]; show (match p 1 with | true => [1] | false => []) = [1]; rw [hp]
      rw [e] at h'
      have h'' : (g 1 && true) = true := h'
      cases b : g 1 with
      | false => rw [b] at h''; exact Bool.noConfusion h''
      | true => rfl
    | true =>
      have e : [0, 1].filter p = [0, 1] := by
        show (match p 0 with | true => 0 :: [1].filter p | false => [1].filter p) = [0, 1]
        rw [a]; show 0 :: (match p 1 with | true => [1] | false => []) = [0, 1]; rw [hp]
      rw [e] at h'
      have h'' : (g 0 && (g 1 && true)) = true := h'
      cases b : g 1 with
      | false => rw [b] at h''; cases c : g 0 <;> rw [c] at h'' <;> exact Bool.noConfusion h''
      | true => rfl
  | n + 1, h => by
    rw [range_succ', filter_append'] at h
    exact units_one_gen p g hp n (all_append' g _ _ h)

theorem gcd_one (m : Nat) : Nat.gcd 1 m = 1 := by
  rw [gcd_go]
  have inner : ∀ f (hf : GH ⟨m % 1, 1⟩ < f), WellFounded.Nat.fix.go GH GF f ⟨m % 1, 1⟩ hf = 1 := by
    intro f hf
    cases f with
    | zero => exact absurd hf (Nat.not_lt_zero _)
    | succ f =>
      show (if h : m % 1 = 0 then 1 else WellFounded.Nat.fix.go GH GF f ⟨1 % (m % 1), m % 1⟩ _) = 1
      rw [dite_eq_left (Nat.mod_one m)]
  have outer : ∀ f (hf : GH ⟨1, m⟩ < f), WellFounded.Nat.fix.go GH GF f ⟨1, m⟩ hf = 1 := by
    intro f hf
    cases f with
    | zero => exact absurd hf (Nat.not_lt_zero _)
    | succ f =>
      show (if h : 1 = 0 then m else WellFounded.Nat.fix.go GH GF f ⟨m % 1, 1⟩ _) = 1
      rw [dite_eq_right (fun h => Nat.noConfusion h)]
      exact inner f _
  exact outer _ _

/-- A predicate true on every unit of n + 2 holds at t = 1. -/
theorem units_one (n : Nat) (g : Nat → Bool) (h : (FermatPrime.units (n + 2)).all g = true) : g 1 = true :=
  units_one_gen (fun t => Nat.beq (Nat.gcd t (n + 2)) 1) g (by show Nat.beq (Nat.gcd 1 (n + 2)) 1 = true; rw [gcd_one]; rfl) n h

def sumL : List Nat → Nat
  | [] => 0
  | x :: l => x + sumL l

theorem tsum1 (m : Nat) : ∀ A : List Nat, A.all (fun x => Nat.blt x m) = true → tsum m 1 A = sumL A
  | [], _ => rfl
  | x :: A, h => by
    have h' : (Nat.blt x m && A.all (fun x => Nat.blt x m)) = true := h
    cases a : Nat.blt x m with
    | false => rw [a] at h'; exact Bool.noConfusion h'
    | true =>
      rw [a] at h'
      show (1 * x) % m + tsum m 1 A = x + sumL A
      rw [Nat.one_mul, mod_lt' x m (Nat.le_of_ble_eq_true a), tsum1 m A h']

/-- **bal at t = 1.** -/
theorem bal_t1 (n : Nat) (A : List Nat) (hA : A.all (fun x => Nat.blt x (n + 2)) = true) (hb : bal (n + 2) A = true) :
    sumL A + sumL A = A.length * (n + 2) := by
  have h := units_one n _ hb
  rw [tsum1 (n + 2) A hA] at h
  exact Nat.eq_of_beq_eq_true h

/-! ## Reflection over coefficient lists -/

def ev (r : Nat) (c : Nat × Nat) : Nat := c.1 + c.2 * r

def sA : List (Nat × Nat) → Nat
  | [] => 0
  | c :: l => c.1 + sA l

def sB : List (Nat × Nat) → Nat
  | [] => 0
  | c :: l => c.2 + sB l

theorem sumL_map (r : Nat) : ∀ S : List (Nat × Nat), sumL (S.map (ev r)) = sA S + sB S * r
  | [] => by show 0 = 0 + 0 * r; exact ((show 0 = 0 + 0*(r) from NatNorm.sound [r] (.lit 0) (.add (.lit 0) (.mul (.lit 0) (.var 0))) rfl))
  | c :: S => by
    show c.1 + c.2 * r + sumL (S.map (ev r)) = c.1 + sA S + (c.2 + sB S) * r
    rw [sumL_map r S]
    exact ((show (c.1) + (c.2)*(r) + ((sA S) + (sB S)*(r)) = (c.1) + (sA S) + ((c.2) + (sB S))*(r) from NatNorm.sound [c.1, c.2, sA S, sB S, r] (.add (.add (.var 0) (.mul (.var 1) (.var 4))) (.add (.var 2) (.mul (.var 3) (.var 4)))) (.add (.add (.var 0) (.var 2)) (.mul (.add (.var 1) (.var 3)) (.var 4))) rfl))

theorem length_map' {α β : Type} (g : α → β) : ∀ l : List α, (l.map g).length = l.length
  | [] => rfl
  | _ :: l => by show (l.map g).length + 1 = l.length + 1; rw [length_map' g l]

/-- the coefficient test: 2Σα + 2Σβ·r = |S|(m₀ + m₁ r) is impossible for every r -/
def chk (m0 m1 : Nat) (S : List (Nat × Nat)) : Bool :=
  let a1 := 2 * sA S; let b1 := 2 * sB S; let a2 := S.length * m0; let b2 := S.length * m1
  (Nat.blt a1 a2 && Nat.ble b1 b2) || (Nat.blt a2 a1 && Nat.ble b2 b1)

def small (m0 m1 : Nat) (c : Nat × Nat) : Bool := Nat.blt c.1 m0 && Nat.ble c.2 m1

theorem lt_lin (a b c d r : Nat) (h1 : a < c) (h2 : b ≤ d) : a + b * r < c + d * r := by
  have ⟨x, hx⟩ := Nat.le.dest h1
  have ⟨y, hy⟩ := Nat.le.dest h2
  rw [← hx, ← hy, ((show (a) + 1 + (x) + ((b) + (y))*(r) = (a) + (b)*(r) + (1 + (x) + (y)*(r)) from NatNorm.sound [a, x, b, y, r] (.add (.add (.add (.var 0) (.lit 1)) (.var 1)) (.mul (.add (.var 2) (.var 3)) (.var 4))) (.add (.add (.var 0) (.mul (.var 2) (.var 4))) (.add (.add (.lit 1) (.var 1)) (.mul (.var 3) (.var 4)))) rfl))]
  exact Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 0) (by
    rw [((show 1 + (x) + (y)*(r) = 1 + ((x) + (y)*(r)) from NatNorm.sound [x, y, r] (.add (.add (.lit 1) (.var 0)) (.mul (.var 1) (.var 2))) (.add (.lit 1) (.add (.var 0) (.mul (.var 1) (.var 2)))) rfl))]; exact Nat.le_add_right 1 _))

theorem small_lt (m0 m1 r : Nat) : ∀ S : List (Nat × Nat), S.all (small m0 m1) = true →
    (S.map (ev r)).all (fun x => Nat.blt x (m0 + m1 * r)) = true
  | [], _ => rfl
  | c :: S, h => by
    have h' : (small m0 m1 c && S.all (small m0 m1)) = true := h
    cases a : small m0 m1 c with
    | false => rw [a] at h'; exact Bool.noConfusion h'
    | true =>
      rw [a] at h'
      have a' : (Nat.blt c.1 m0 && Nat.ble c.2 m1) = true := a
      cases b1 : Nat.blt c.1 m0 <;> cases b2 : Nat.ble c.2 m1 <;> rw [b1, b2] at a'
      · exact Bool.noConfusion a'
      · exact Bool.noConfusion a'
      · exact Bool.noConfusion a'
      · show (Nat.blt (ev r c) (m0 + m1 * r) && (S.map (ev r)).all _) = true
        have lt : ev r c < m0 + m1 * r := lt_lin _ _ _ _ r (Nat.le_of_ble_eq_true b1) (Nat.le_of_ble_eq_true b2)
        have : Nat.blt (ev r c) (m0 + m1 * r) = true := Nat.ble_eq_true_of_le lt
        rw [this, small_lt m0 m1 r S h']; rfl

theorem lin_bal_false (n m0 m1 r : Nat) (hm : m0 + m1 * r = n + 2) (S : List (Nat × Nat))
    (hs : S.all (small m0 m1) = true) (hc : chk m0 m1 S = true) : bal (n + 2) (S.map (ev r)) = false := by
  cases hb : bal (n + 2) (S.map (ev r)) with
  | false => rfl
  | true =>
    have e := bal_t1 n _ (hm ▸ small_lt m0 m1 r S hs) hb
    rw [sumL_map, length_map', ← hm] at e
    have e2 : 2 * sA S + 2 * sB S * r = S.length * m0 + S.length * m1 * r := by
      rw [((show 2*(sA S) + 2*(sB S)*(r) = (sA S) + (sB S)*(r) + ((sA S) + (sB S)*(r)) from NatNorm.sound [sA S, sB S, r] (.add (.mul (.lit 2) (.var 0)) (.mul (.mul (.lit 2) (.var 1)) (.var 2))) (.add (.add (.var 0) (.mul (.var 1) (.var 2))) (.add (.var 0) (.mul (.var 1) (.var 2)))) rfl)), e]
      exact ((show (S.length)*((m0) + (m1)*(r)) = (S.length)*(m0) + (S.length)*(m1)*(r) from NatNorm.sound [S.length, m0, m1, r] (.mul (.var 0) (.add (.var 1) (.mul (.var 2) (.var 3)))) (.add (.mul (.var 0) (.var 1)) (.mul (.mul (.var 0) (.var 2)) (.var 3))) rfl))
    have hc' : ((Nat.blt (2 * sA S) (S.length * m0) && Nat.ble (2 * sB S) (S.length * m1)) ||
        (Nat.blt (S.length * m0) (2 * sA S) && Nat.ble (S.length * m1) (2 * sB S))) = true := hc
    cases c1 : Nat.blt (2 * sA S) (S.length * m0) <;> cases c2 : Nat.ble (2 * sB S) (S.length * m1) <;>
      cases c3 : Nat.blt (S.length * m0) (2 * sA S) <;> cases c4 : Nat.ble (S.length * m1) (2 * sB S) <;>
      rw [c1, c2, c3, c4] at hc' <;> first
        | exact Bool.noConfusion hc'
        | exact absurd (e2 ▸ lt_lin _ _ _ _ r (Nat.le_of_ble_eq_true c1) (Nat.le_of_ble_eq_true c2)) (Nat.lt_irrefl _)
        | exact absurd (e2 ▸ lt_lin _ _ _ _ r (Nat.le_of_ble_eq_true c3) (Nat.le_of_ble_eq_true c4)) (Nat.lt_irrefl _)

def splitsG {α : Type} : List α → List (List α × List α)
  | [] => [([], [])]
  | x :: l => (splitsG l).flatMap (fun p => [(x :: p.1, p.2), (p.1, x :: p.2)])

theorem splits_eq : ∀ l : List Nat, splits l = splitsG l
  | [] => rfl
  | x :: l => by
    show (splits l).flatMap _ = (splitsG l).flatMap _
    rw [splits_eq l]

theorem splits_map {α β : Type} (g : α → β) : ∀ l : List α,
    splitsG (l.map g) = (splitsG l).map (fun p => (p.1.map g, p.2.map g))
  | [] => rfl
  | x :: l => by
    show (splitsG (l.map g)).flatMap (fun p => [(g x :: p.1, p.2), (p.1, g x :: p.2)])
      = ((splitsG l).flatMap (fun p => [(x :: p.1, p.2), (p.1, x :: p.2)])).map (fun p => (p.1.map g, p.2.map g))
    rw [splits_map g l]
    generalize splitsG l = L
    induction L with
    | nil => rfl
    | cons p L ih =>
      show (g x :: p.1.map g, p.2.map g) :: (p.1.map g, g x :: p.2.map g) ::
          List.flatMap (fun p => [(g x :: p.1, p.2), (p.1, g x :: p.2)]) (L.map (fun p => (p.1.map g, p.2.map g)))
        = (g x :: p.1.map g, p.2.map g) :: (p.1.map g, g x :: p.2.map g) ::
          List.map (fun p => (p.1.map g, p.2.map g)) (List.flatMap (fun p => [(x :: p.1, p.2), (p.1, x :: p.2)]) L)
      rw [ih]

def chkSplit (m0 m1 : Nat) (p : List (Nat × Nat) × List (Nat × Nat)) : Bool :=
  p.1.isEmpty || p.2.isEmpty || chk m0 m1 p.1 || chk m0 m1 p.2

theorem sub_small (m0 m1 : Nat) : ∀ (l : List (Nat × Nat)), l.all (small m0 m1) = true →
    (splitsG l).all (fun p => p.1.all (small m0 m1) && p.2.all (small m0 m1)) = true := by
  intro l; induction l with
  | nil => intro _; rfl
  | cons x l ih =>
    intro h
    have h' : (small m0 m1 x && l.all (small m0 m1)) = true := h
    cases a : small m0 m1 x with
    | false => rw [a] at h'; exact Bool.noConfusion h'
    | true =>
      rw [a] at h'
      have ih' := ih h'
      show ((splitsG l).flatMap (fun p => [(x :: p.1, p.2), (p.1, x :: p.2)])).all _ = true
      generalize splitsG l = L at ih'
      induction L with
      | nil => rfl
      | cons p L ihL =>
        have q : ((p.1.all (small m0 m1) && p.2.all (small m0 m1)) && L.all _) = true := ih'
        cases b1 : p.1.all (small m0 m1) <;> cases b2 : p.2.all (small m0 m1) <;> rw [b1, b2] at q
        · exact Bool.noConfusion q
        · exact Bool.noConfusion q
        · exact Bool.noConfusion q
        · show (((small m0 m1 x && p.1.all (small m0 m1)) && p.2.all (small m0 m1)) &&
            ((p.1.all (small m0 m1) && (small m0 m1 x && p.2.all (small m0 m1))) &&
              (List.flatMap (fun p => [(x :: p.1, p.2), (p.1, x :: p.2)]) L).all
                (fun p => p.1.all (small m0 m1) && p.2.all (small m0 m1)))) = true
          rw [a, b1, b2, ihL q]; rfl

/-- **Reflection.** If every splitting passes chkSplit, the family is irreducible for every r. -/
theorem indec_lin (n m0 m1 r : Nat) (hm : m0 + m1 * r = n + 2) (co : List (Nat × Nat))
    (hs : co.all (small m0 m1) = true) (hsp : (splitsG co).all (chkSplit m0 m1) = true) :
    indec (n + 2) (co.map (ev r)) = true := by
  unfold indec
  rw [splits_eq, splits_map]
  have hb := APPair.all_and _ _ _ (sub_small m0 m1 co hs) hsp
  rw [Reach49.all_map]
  apply all_imp _ _ _ _ hb
  intro p hp
  have hp' : ((p.1.all (small m0 m1) && p.2.all (small m0 m1)) && chkSplit m0 m1 p) = true := hp
  cases s1 : p.1.all (small m0 m1) <;> cases s2 : p.2.all (small m0 m1) <;> rw [s1, s2] at hp'
  · exact Bool.noConfusion hp'
  · exact Bool.noConfusion hp'
  · exact Bool.noConfusion hp'
  · have hc : (p.1.isEmpty || p.2.isEmpty || chk m0 m1 p.1 || chk m0 m1 p.2) = true := hp'
    show ((p.1.map (ev r)).isEmpty || (p.2.map (ev r)).isEmpty || !(bal (n + 2) (p.1.map (ev r)) && bal (n + 2) (p.2.map (ev r)))) = true
    have em : ∀ l : List (Nat × Nat), (l.map (ev r)).isEmpty = l.isEmpty := fun l => by cases l <;> rfl
    rw [em, em]
    cases e1 : p.1.isEmpty
    · cases e2 : p.2.isEmpty
      · rw [e1, e2] at hc
        cases k1 : chk m0 m1 p.1
        · rw [k1] at hc
          have k2 : chk m0 m1 p.2 = true := hc
          rw [lin_bal_false n m0 m1 r hm p.2 s2 k2]
          cases bal (n + 2) (p.1.map (ev r)) <;> rfl
        · rw [lin_bal_false n m0 m1 r hm p.1 s1 k1]; rfl
      · rfl
    · rfl

def co1 : List (Nat × Nat) := [(1, 0), (9, 1), (17, 2), (25, 3), (20, 2), (24, 4)]

theorem co1_small : co1.all (small 32 4) = true := rfl
theorem co1_splits : (splitsG co1).all (chkSplit 32 4) = true := rfl

/-- **AP(m/4) + (m/2 + 4, m − 8) is irreducible for every m = 4(8 + r).** -/
theorem fam1_indec (r : Nat) : indec (30 + 4 * r + 2) (co1.map (ev r)) = true :=
  indec_lin (30 + 4 * r) 32 4 r ((show 32 + 4*(r) = 30 + 4*(r) + 2 from NatNorm.sound [r] (.add (.lit 32) (.mul (.lit 4) (.var 0))) (.add (.add (.lit 30) (.mul (.lit 4) (.var 0))) (.lit 2)) rfl)) co1 co1_small co1_splits

/-- The same in q: for q ≥ 8 and 8 + b = 4q, [1, 1+q, 1+2q, 1+3q, 2q+4, b] is irreducible in m = 4q. -/
theorem fam1_indec_q (q b : Nat) (hq : 8 ≤ q) (hb : 8 + b = 4 * q) :
    indec (4 * q) [1, 1 + q, 1 + 2 * q, 1 + 3 * q, 2 * q + 4, b] = true := by
  have ⟨r, hr⟩ := Nat.le.dest hq
  have e1 := fam1_indec r
  have hb' : b = 24 + 4 * r := by
    apply add_right_cancel' _ _ 8
    rw [Nat.add_comm b 8, hb, ← hr]; exact ((show 4*(8 + (r)) = 24 + 4*(r) + 8 from NatNorm.sound [r] (.mul (.lit 4) (.add (.lit 8) (.var 0))) (.add (.add (.lit 24) (.mul (.lit 4) (.var 0))) (.lit 8)) rfl))
  have eq : [1, 1 + q, 1 + 2 * q, 1 + 3 * q, 2 * q + 4, b] = co1.map (ev r) := by
    rw [hb', ← hr]
    show [1, 1 + (8 + r), 1 + 2 * (8 + r), 1 + 3 * (8 + r), 2 * (8 + r) + 4, 24 + 4 * r]
      = [1 + 0 * r, 9 + 1 * r, 17 + 2 * r, 25 + 3 * r, 20 + 2 * r, 24 + 4 * r]
    rw [((show 1 + 0*(r) = 1 from NatNorm.sound [r] (.add (.lit 1) (.mul (.lit 0) (.var 0))) (.lit 1) rfl)), ((show 1 + (8 + (r)) = 9 + 1*(r) from NatNorm.sound [r] (.add (.lit 1) (.add (.lit 8) (.var 0))) (.add (.lit 9) (.mul (.lit 1) (.var 0))) rfl)), ((show 1 + 2*(8 + (r)) = 17 + 2*(r) from NatNorm.sound [r] (.add (.lit 1) (.mul (.lit 2) (.add (.lit 8) (.var 0)))) (.add (.lit 17) (.mul (.lit 2) (.var 0))) rfl)), ((show 1 + 3*(8 + (r)) = 25 + 3*(r) from NatNorm.sound [r] (.add (.lit 1) (.mul (.lit 3) (.add (.lit 8) (.var 0)))) (.add (.lit 25) (.mul (.lit 3) (.var 0))) rfl)),
      ((show 2*(8 + (r)) + 4 = 20 + 2*(r) from NatNorm.sound [r] (.add (.mul (.lit 2) (.add (.lit 8) (.var 0))) (.lit 4)) (.add (.lit 20) (.mul (.lit 2) (.var 0))) rfl))]
  rw [eq, ← hr, ((show 4*(8 + (r)) = 30 + 4*(r) + 2 from NatNorm.sound [r] (.mul (.lit 4) (.add (.lit 8) (.var 0))) (.add (.add (.lit 30) (.mul (.lit 4) (.var 0))) (.lit 2)) rfl))]
  exact e1

end APPairIrrGen

#print axioms APPairIrrGen.range_succ'
#print axioms APPairIrrGen.gcd_one
#print axioms APPairIrrGen.units_one
#print axioms APPairIrrGen.bal_t1
#print axioms APPairIrrGen.splits_map
#print axioms APPairIrrGen.lin_bal_false
#print axioms APPairIrrGen.indec_lin
#print axioms APPairIrrGen.fam1_indec
#print axioms APPairIrrGen.fam1_indec_q
