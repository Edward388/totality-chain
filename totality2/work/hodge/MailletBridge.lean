/-
  hodge/MailletBridge.lean — T41 cycle 1716 (goal G849c): balanced characters of degree p = q + 1 and the
  Maillet-type matrix A[t][x] = 2⟨t x⟩ − p (1 ≤ t, x ≤ h). For a list c with entries in (0, p) put
  G_x = #x(c) − #(p − x)(c). If c is balanced for 1 ≤ t ≤ h (2 T_t(c) = |c| p), then row_t · G = 0 for each t
  (given the finite check deltaOK: row_t · D(y) = 2⟨t y⟩ − p for 1 ≤ y ≤ q, where D(y) is G of the one-entry list).
  With an integer certificate B · A = d · I (hodge/MailletLin) this forces G = 0: every x has as many copies as
  p − x, i.e. c is a union of complementary pairs — at every length. Lean 4 core, hand proofs, no axioms.
-/
import hodge.MailletLin

namespace MailletBridge
open MailletLin LibInt

/-- s, s+1, …, s+k−1. -/
def rng : Nat → Nat → List Nat
  | _, 0 => []
  | s, k + 1 => s :: rng (s + 1) k

/-- Number of copies of x in a list. -/
def cnt (x : Nat) : List Nat → Nat
  | [] => 0
  | y :: l => cond (Nat.beq x y) 1 0 + cnt x l

def ind (b : Bool) : Int := cond b 1 0

/-- The sum T_t(c) = Σ ⟨t c_i⟩. -/
def tsum (m t : Nat) : List Nat → Nat
  | [] => 0
  | a :: l => (t * a) % m + tsum m t l

def rowA (p t : Nat) (xs : List Nat) : List Int := xs.map (fun x => 2 * (((t * x) % p : Nat) : Int) - p)

def Gv (p : Nat) (xs c : List Nat) : List Int := xs.map (fun x => (cnt x c : Int) - (cnt (p - x) c : Int))

def Dv (p : Nat) (xs : List Nat) (y : Nat) : List Int := xs.map (fun x => ind (Nat.beq x y) - ind (Nat.beq (p - x) y))

def sumT (p t : Nat) : List Nat → Int
  | [] => 0
  | y :: l => (2 * (((t * y) % p : Nat) : Int) - p) + sumT p t l

/-- Finite check for p = q + 1: row_t · D(y) = 2⟨t y⟩ − p for 1 ≤ t ≤ h, 1 ≤ y ≤ q. -/
def deltaOK (q h : Nat) : Bool :=
  (rng 1 h).all (fun t => (rng 1 q).all (fun y =>
    decide (dot (rowA (q + 1) t (rng 1 h)) (Dv (q + 1) (rng 1 h) y) = 2 * (((t * y) % (q + 1) : Nat) : Int) - (q + 1 : Nat))))

theorem len_map {α β : Type} (f : α → β) : ∀ xs : List α, (xs.map f).length = xs.length
  | [] => rfl
  | _ :: xs => congrArg (· + 1) (len_map f xs)

theorem len_rng : ∀ s k : Nat, (rng s k).length = k
  | _, 0 => rfl
  | s, k + 1 => congrArg (· + 1) (len_rng (s + 1) k)

theorem and_true_left : ∀ {a b : Bool}, (a && b) = true → a = true
  | true, _, _ => rfl
  | false, _, h => Bool.noConfusion h

theorem and_true_right : ∀ {a b : Bool}, (a && b) = true → b = true
  | true, _, h => h
  | false, _, h => Bool.noConfusion h

theorem le_cases {s y : Nat} (h : s ≤ y) : y = s ∨ s + 1 ≤ y := by
  cases h with
  | refl => exact Or.inl rfl
  | step h' => exact Or.inr (Nat.succ_le_succ h')

theorem succ_add' (s k : Nat) : s + 1 + k = s + (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (· + 1) ih

theorem lt_irrefl' : ∀ s : Nat, ¬ s < s
  | 0, h => Nat.noConfusion (Nat.eq_zero_of_le_zero h)
  | s + 1, h => lt_irrefl' s (Nat.le_of_succ_le_succ h)

/-- Every element of rng s k satisfies P when the Boolean check holds. -/
theorem all_rng (P : Nat → Bool) : ∀ (k s y : Nat), (rng s k).all P = true → s ≤ y → y < s + k → P y = true
  | 0, s, y, _, h1, h2 => absurd (Nat.lt_of_lt_of_le h2 h1) (lt_irrefl' y)
  | k + 1, s, y, h, h1, h2 => by
    have h' : (P s && (rng (s + 1) k).all P) = true := h
    cases le_cases h1 with
    | inl e => rw [e]; exact and_true_left h'
    | inr e =>
      apply all_rng P k (s + 1) y (and_true_right h') e
      rw [succ_add']; exact h2

theorem natCast_add (a b : Nat) : ((a + b : Nat) : Int) = (a : Int) + (b : Int) := rfl

theorem natCast_mul (a b : Nat) : ((a * b : Nat) : Int) = (a : Int) * (b : Int) := rfl

theorem cond_cast (b : Bool) : ((cond b 1 0 : Nat) : Int) = ind b := by
  cases b <;> rfl

theorem G_nil (p : Nat) : ∀ xs : List Nat, Gv p xs [] = zeros xs.length
  | [] => rfl
  | _ :: xs => by
    show (((0 : Nat) : Int) - ((0 : Nat) : Int)) :: Gv p xs [] = 0 :: zeros xs.length
    rw [G_nil p xs]
    rfl

theorem G_cons (p y : Nat) (l : List Nat) : ∀ xs : List Nat, Gv p xs (y :: l) = addV (Gv p xs l) (Dv p xs y)
  | [] => rfl
  | x :: xs => by
    show (((cond (Nat.beq x y) 1 0 + cnt x l : Nat) : Int) - ((cond (Nat.beq (p - x) y) 1 0 + cnt (p - x) l : Nat) : Int))
        :: Gv p xs (y :: l)
      = (((cnt x l : Int) - (cnt (p - x) l : Int)) + (ind (Nat.beq x y) - ind (Nat.beq (p - x) y)))
        :: addV (Gv p xs l) (Dv p xs y)
    rw [G_cons p y l xs, natCast_add, natCast_add, cond_cast, cond_cast]
    generalize ind (Nat.beq x y) = a
    generalize ind (Nat.beq (p - x) y) = b
    generalize ((cnt x l : Nat) : Int) = u
    generalize ((cnt (p - x) l : Nat) : Int) = v
    have e : a + u - (b + v) = u - v + (a - b) := by lib_int
    rw [e]

theorem dot_addV_r : ∀ r u v : List Int, u.length = v.length → dot r (addV u v) = dot r u + dot r v
  | [], _, _, _ => by
    show (0 : Int) = 0 + 0
    rfl
  | _ :: _, [], [], _ => by
    show (0 : Int) = 0 + 0
    rfl
  | _ :: _, [], _ :: _, h => Nat.noConfusion h
  | _ :: _, _ :: _, [], h => Nat.noConfusion h
  | a :: rs, x :: xs, y :: ys, h => by
    show a * (x + y) + dot rs (addV xs ys) = (a * x + dot rs xs) + (a * y + dot rs ys)
    rw [dot_addV_r rs xs ys (Nat.succ.inj h)]
    generalize dot rs xs = P
    generalize dot rs ys = Q
    lib_int

theorem decide_eq {a b : Int} (h : decide (a = b) = true) : a = b := of_decide_eq_true h

/-- row_t · G(c) = Σ_{y ∈ c} (2⟨t y⟩ − p), given the finite check. -/
theorem dot_G (q h t : Nat) (hD : deltaOK q h = true) (ht1 : 1 ≤ t) (ht2 : t < 1 + h) :
    ∀ c : List Nat, (∀ y, y ∈ c → 1 ≤ y ∧ y < 1 + q) →
      dot (rowA (q + 1) t (rng 1 h)) (Gv (q + 1) (rng 1 h) c) = sumT (q + 1) t c
  | [], _ => by
    rw [G_nil]
    exact dot_zeros_right _ _
  | y :: l, hc => by
    have hy := hc y (List.Mem.head l)
    have hl : ∀ z, z ∈ l → 1 ≤ z ∧ z < 1 + q := fun z hz => hc z (List.Mem.tail y hz)
    have hrow := all_rng _ h 1 t hD ht1 ht2
    have hdy := decide_eq (all_rng _ q 1 y hrow hy.1 hy.2)
    rw [G_cons, dot_addV_r _ _ _ (by rw [Gv, Dv, len_map, len_map]), hdy, dot_G q h t hD ht1 ht2 l hl]
    show sumT (q + 1) t l + (2 * (((t * y) % (q + 1) : Nat) : Int) - ((q + 1 : Nat) : Int))
      = (2 * (((t * y) % (q + 1) : Nat) : Int) - ((q + 1 : Nat) : Int)) + sumT (q + 1) t l
    exact i_add_comm _ _

theorem sumT_eq (p t : Nat) : ∀ c : List Nat,
    sumT p t c = ((tsum p t c : Nat) : Int) + ((tsum p t c : Nat) : Int) - ((c.length * p : Nat) : Int)
  | [] => by
    show (0 : Int) = 0 + 0 - 0 * ((p : Nat) : Int)
    generalize ((p : Nat) : Int) = P
    lib_int
  | y :: l => by
    show (2 * (((t * y) % p : Nat) : Int) - ((p : Nat) : Int)) + sumT p t l = _
    rw [sumT_eq p t l]
    show (2 * (((t * y) % p : Nat) : Int) - ((p : Nat) : Int))
        + (((tsum p t l : Nat) : Int) + ((tsum p t l : Nat) : Int) - ((l.length : Nat) : Int) * ((p : Nat) : Int))
      = (((t * y) % p : Nat) : Int) + ((tsum p t l : Nat) : Int) + ((((t * y) % p : Nat) : Int) + ((tsum p t l : Nat) : Int))
        - (((l.length : Nat) : Int) + 1) * ((p : Nat) : Int)
    generalize (((t * y) % p : Nat) : Int) = r
    generalize ((tsum p t l : Nat) : Int) = T
    generalize ((l.length : Nat) : Int) = L
    generalize ((p : Nat) : Int) = P
    lib_int

theorem sumT_zero (p t : Nat) (c : List Nat) (hb : tsum p t c + tsum p t c = c.length * p) : sumT p t c = 0 := by
  rw [sumT_eq, ← natCast_add, hb]
  generalize ((c.length * p : Nat) : Int) = z
  lib_int

/-- Rows with zero dot product give the zero vector. -/
theorem mv_rows (row : Nat → List Int) (g : List Int) :
    ∀ (k s : Nat), (∀ t, s ≤ t → t < s + k → dot (row t) g = 0) → mv ((rng s k).map row) g = zeros k
  | 0, _, _ => rfl
  | k + 1, s, hz => by
    show dot (row s) g :: mv ((rng (s + 1) k).map row) g = 0 :: zeros k
    have h0 : dot (row s) g = 0 := hz s (Nat.le_refl s) (Nat.succ_le_succ (Nat.le_add_right s k))
    have h1 : mv ((rng (s + 1) k).map row) g = zeros k := by
      apply mv_rows row g k (s + 1)
      intro t ht1 ht2
      apply hz t (Nat.le_of_succ_le ht1)
      rw [← succ_add']; exact ht2
    rw [h0, h1]

theorem beq_refl : ∀ a : Nat, Nat.beq a a = true
  | 0 => rfl
  | a + 1 => beq_refl a

theorem sub_zero_eq (a b : Nat) (h : (a : Int) - (b : Int) = 0) : a = b := by
  have e : (a : Int) = ((a : Int) - (b : Int)) + (b : Int) := by
    generalize (a : Int) = u
    generalize (b : Int) = v
    lib_int
  rw [h] at e
  have e2 : (a : Int) = (b : Int) := by
    rw [e]
    generalize (b : Int) = v
    lib_int
  exact Int.ofNat.inj e2

theorem all_of_zero (p : Nat) (c : List Nat) : ∀ xs : List Nat, Gv p xs c = zeros xs.length →
    xs.all (fun x => Nat.beq (cnt x c) (cnt (p - x) c)) = true
  | [], _ => rfl
  | x :: xs, h => by
    have h1 : (cnt x c : Int) - (cnt (p - x) c : Int) = 0 := (List.cons.inj h).1
    have h2 : Gv p xs c = zeros xs.length := (List.cons.inj h).2
    show (Nat.beq (cnt x c) (cnt (p - x) c) && xs.all (fun x => Nat.beq (cnt x c) (cnt (p - x) c))) = true
    rw [sub_zero_eq _ _ h1, beq_refl, all_of_zero p c xs h2]
    rfl

/-- **Bridge.** For p = q + 1, an invertibility certificate for A[t][x] = 2⟨t x⟩ − p (1 ≤ t, x ≤ h) and the
    finite check deltaOK, every list with entries in (0, p) that is balanced for 1 ≤ t ≤ h has
    #x = #(p − x) for 1 ≤ x ≤ h: it is a union of complementary pairs. -/
theorem pairs_of_bal (q h : Nat) (d : Int) (hd : d ≠ 0) (A B : List (List Int))
    (hA : allLen h A = true) (hc : lcs h B A = sid d h)
    (hAdef : A = (rng 1 h).map (fun t => rowA (q + 1) t (rng 1 h))) (hD : deltaOK q h = true)
    (c : List Nat) (hr : ∀ y, y ∈ c → 0 < y ∧ y < q + 1)
    (hb : ∀ t, 1 ≤ t → t < 1 + h → tsum (q + 1) t c + tsum (q + 1) t c = c.length * (q + 1)) :
    (rng 1 h).all (fun x => Nat.beq (cnt x c) (cnt (q + 1 - x) c)) = true := by
  have hr' : ∀ y, y ∈ c → 1 ≤ y ∧ y < 1 + q := fun y hy =>
    ⟨(hr y hy).1, by rw [Nat.add_comm]; exact (hr y hy).2⟩
  have hz : mv A (Gv (q + 1) (rng 1 h) c) = zeros A.length := by
    rw [hAdef, len_map, len_rng]
    apply mv_rows _ _ h 1
    intro t ht1 ht2
    rw [dot_G q h t hD ht1 ht2 c hr']
    exact sumT_zero _ _ _ (hb t ht1 ht2)
  have hg : (Gv (q + 1) (rng 1 h) c).length = h := by rw [Gv, len_map, len_rng]
  have h0 := kernel_zero h d hd A B hA hc _ hg hz
  apply all_of_zero (q + 1) c (rng 1 h)
  rw [len_rng]; exact h0

end MailletBridge

#print axioms MailletBridge.all_rng
#print axioms MailletBridge.G_cons
#print axioms MailletBridge.dot_addV_r
#print axioms MailletBridge.dot_G
#print axioms MailletBridge.sumT_eq
#print axioms MailletBridge.sumT_zero
#print axioms MailletBridge.mv_rows
#print axioms MailletBridge.sub_zero_eq
#print axioms MailletBridge.all_of_zero
#print axioms MailletBridge.pairs_of_bal
