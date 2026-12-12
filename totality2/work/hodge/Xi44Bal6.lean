/-
  hodge/Xi44Bal6.lean — T41 (G479c-t3): every balanced tuple of degree 44 and length ≤ 6 has τ = 0, where τ is the
  parity of the number of entries 11 or 33 (hodge/Xi44Tau). With Xi44Tau (τ vanishes on pairs and Hasse–Davenport
  tuples, τ(ξ_44) = 1) this shows that ξ_44 is not congruent, modulo the integer span of pairs and Hasse–Davenport
  tuples, to any balanced tuple of length ≤ 6.

  Proof. Write P, Q for the numbers of units ≡ 1, 3 mod 4, n11, n33, and E0, E2 for the even entries ≡ 0, 2 mod 4.
  (i) Weight identity: summing the balance equations Σ_x (tx mod 44) = 22·len with the sign χ_4(t) gives
      Σ_x w(x) = 0 with w = −44 χ_4 on units, w(11) = −220, w(33) = 220, w = 0 on even x (a table checked by rfl),
      i.e. 2(44P + 220 n11) = 2(44Q + 220 n33).
  (ii) The equation for t = 1, with x = 4q(x) + r(x): 2(4Σq + (P + n33) + 3(Q + n11) + 2E2) = 44·len.
  (iii) A finite check over (P, Q, n11, n33, E0, E2) with sum ≤ 6 and n11 + n33 odd: (i) and (ii) never hold.
    sm, allT, bal, lsumN, wT, ssum, allLt, row, leaf, fin
    andL, andR, aac, ssum_nil, ssum_cons, ssum_ws, bal_part, lsum_add, lsum_mul, lsum_congr, lsum_one, sm_eq,
    allLt_spec, rows, fin_ok, nodd_add, par_nodd, bal6_tau

  Lean 4 core plus lib/BoolNat, hodge/Xi44Tau. Proofs by hand and rfl.
-/
import lib.BoolNat
import hodge.Xi44Tau

namespace Xi44Bal6
open LibBoolNat

def U1 : List Nat := [1, 5, 9, 13, 17, 21, 25, 29, 37, 41]
def U3 : List Nat := [3, 7, 15, 19, 23, 27, 31, 35, 39, 43]

def sm (t : Nat) : List Nat → Nat
  | [] => 0
  | x :: a => (t * x) % 44 + sm t a

def allT (a : List Nat) : List Nat → Bool
  | [] => true
  | t :: T => Nat.beq (2 * sm t a) (44 * a.length) && allT a T

/-- Shioda's condition in degree 44: Σ_x (tx mod 44) = 22·len for every unit t -/
def bal (a : List Nat) : Bool := allT a U1 && allT a U3

def lsumN (f : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x :: a => f x + lsumN f a

def wT : List Nat → Nat → Nat
  | [], _ => 0
  | t :: T, x => (t * x) % 44 + wT T x

def ssum (a : List Nat) : List Nat → Nat
  | [] => 0
  | t :: T => sm t a + ssum a T

theorem andL {a b : Bool} (h : (a && b) = true) : a = true := by
  revert h; cases a <;> cases b <;> intro h <;> first | rfl | cases h

theorem andR {a b : Bool} (h : (a && b) = true) : b = true := by
  revert h; cases a <;> cases b <;> intro h <;> first | rfl | cases h

theorem orR {a b : Bool} (h : (a || b) = true) (ha : a = false) : b = true := by
  revert h; rw [ha]; intro h; exact h

theorem aac (A B C D : Nat) : (A + B) + (C + D) = (A + C) + (B + D) := by
  rw [Nat.add_assoc, Nat.add_assoc, Nat.add_left_comm B C D]

theorem zmul : ∀ L : Nat, 0 * L = 0
  | 0 => rfl
  | L + 1 => show 0 * L + 0 = 0 from (Nat.add_zero _).trans (zmul L)

theorem zadd : ∀ L : Nat, 0 + L = L
  | 0 => rfl
  | L + 1 => congrArg (· + 1) (zadd L)

theorem smul (n : Nat) : ∀ X : Nat, (n + 1) * X = n * X + X
  | 0 => rfl
  | X + 1 => by
    show (n + 1) * X + (n + 1) = (n * X + n) + (X + 1)
    rw [smul n X, Nat.add_assoc, Nat.add_assoc, Nat.add_left_comm X n 1]

theorem rcancel {m n : Nat} : ∀ k, m + k = n + k → m = n
  | 0, h => h
  | k + 1, h => rcancel k (Nat.succ.inj h)

theorem lcancel {n m k : Nat} (h : n + m = n + k) : m = k := by
  rw [Nat.add_comm n m, Nat.add_comm n k] at h
  exact rcancel n h

theorem ssum_nil : ∀ T, ssum [] T = 0
  | [] => rfl
  | _ :: T => (congrArg (fun z => 0 + z) (ssum_nil T)).trans (Nat.add_zero 0)

theorem ssum_cons (x : Nat) (a : List Nat) : ∀ T, ssum (x :: a) T = wT T x + ssum a T
  | [] => rfl
  | t :: T => by
    show ((t * x) % 44 + sm t a) + ssum (x :: a) T = ((t * x) % 44 + wT T x) + (sm t a + ssum a T)
    rw [ssum_cons x a T, aac]

theorem ssum_ws (T : List Nat) : ∀ a, ssum a T = lsumN (wT T) a
  | [] => ssum_nil T
  | x :: a => by
    show ssum (x :: a) T = wT T x + lsumN (wT T) a
    rw [ssum_cons x a T, ssum_ws T a]

theorem bal_part (a : List Nat) : ∀ T, allT a T = true → 2 * ssum a T = T.length * (44 * a.length)
  | [], _ => by
    show 2 * 0 = 0 * (44 * a.length)
    exact (zmul _).symm
  | t :: T, h => by
    have h1 := beq_eq (andL h)
    have h2 := bal_part a T (andR h)
    show 2 * (sm t a + ssum a T) = (T.length + 1) * (44 * a.length)
    rw [Nat.left_distrib, h1, h2, smul T.length (44 * a.length), Nat.add_comm]

theorem lsum_add (f g : Nat → Nat) : ∀ a, lsumN (fun x => f x + g x) a = lsumN f a + lsumN g a
  | [] => rfl
  | x :: a => by
    show (f x + g x) + lsumN (fun x => f x + g x) a = (f x + lsumN f a) + (g x + lsumN g a)
    rw [lsum_add f g a, aac]

theorem lsum_mul (c : Nat) (f : Nat → Nat) : ∀ a, lsumN (fun x => c * f x) a = c * lsumN f a
  | [] => rfl
  | x :: a => by
    show c * f x + lsumN (fun x => c * f x) a = c * (f x + lsumN f a)
    rw [lsum_mul c f a, Nat.left_distrib]

theorem lsum_congr (f g : Nat → Nat) : ∀ a : List Nat, (∀ x, x ∈ a → f x = g x) → lsumN f a = lsumN g a
  | [], _ => rfl
  | x :: a, h => by
    show f x + lsumN f a = g x + lsumN g a
    rw [h x (List.Mem.head a), lsum_congr f g a (fun y hy => h y (List.Mem.tail x hy))]

theorem lsum_one : ∀ a : List Nat, lsumN (fun _ => 1) a = a.length
  | [] => rfl
  | x :: a => by
    show 1 + lsumN (fun _ => 1) a = a.length + 1
    rw [lsum_one a, Nat.add_comm]

theorem sm_eq (t : Nat) : ∀ a, sm t a = lsumN (fun x => (t * x) % 44) a
  | [] => rfl
  | x :: a => by
    show (t * x) % 44 + sm t a = (t * x) % 44 + lsumN (fun x => (t * x) % 44) a
    rw [sm_eq t a]

def allLt : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | k + 1, f => f k && allLt k f

theorem allLt_spec (f : Nat → Bool) : ∀ n, allLt n f = true → ∀ x, x < n → f x = true
  | 0, _, x, hx => absurd hx (Nat.not_lt_zero x)
  | k + 1, h, x, hx => by
    have hk := andL h
    have hr := andR h
    have hle : x ≤ k := Nat.le_of_lt_succ hx
    cases hle with
    | refl => exact hk
    | step h' => exact allLt_spec f _ hr x (Nat.lt_succ_of_le h')

def memB : List Nat → Nat → Bool
  | [], _ => false
  | t :: T, x => Nat.beq t x || memB T x

def i1 (x : Nat) : Nat := cond (memB U1 x) 1 0
def i3 (x : Nat) : Nat := cond (memB U3 x) 1 0
def i11 (x : Nat) : Nat := cond (Nat.beq x 11) 1 0
def i33 (x : Nat) : Nat := cond (Nat.beq x 33) 1 0
def iE0 (x : Nat) : Nat := cond (Nat.beq (x % 4) 0) 1 0
def iE2 (x : Nat) : Nat := cond (Nat.beq (x % 4) 2) 1 0
def qq (x : Nat) : Nat := (1 * x) % 44 / 4

def nodd : Nat → Bool
  | 0 => false
  | n + 1 => !nodd n

def bEqB : Bool → Bool → Bool
  | true, true => true
  | true, false => false
  | false, true => false
  | false, false => true

/-- the per-entry facts: weight identity, t = 1 residue, partition into classes, parity -/
def row (x : Nat) : Bool :=
  Nat.beq (wT U1 x + (44 * i1 x + 220 * i11 x)) (wT U3 x + (44 * i3 x + 220 * i33 x)) &&
  (Nat.beq ((1 * x) % 44) (4 * qq x + (i1 x + i33 x) + 3 * (i3 x + i11 x) + 2 * iE2 x) &&
  (Nat.beq (i1 x + i3 x + i11 x + i33 x + iE0 x + iE2 x) 1 &&
  (bEqB (Nat.beq x 11 || Nat.beq x 33) (nodd (i11 x + i33 x)) &&
    (Nat.beq (i11 x + i33 x) 0 || Nat.beq (i11 x + i33 x) 1))))

set_option maxRecDepth 100000 in
theorem rows : allLt 44 row = true := rfl

def leaf (P Q b c e0 e2 : Nat) : Bool :=
  !(Nat.ble (P + Q + b + c + e0 + e2) 6) || (!(nodd (b + c)) ||
  (!(Nat.beq (2 * (44 * P + 220 * b)) (2 * (44 * Q + 220 * c))) ||
  allLt 34 (fun q => !(Nat.beq (2 * (4 * q + (P + c) + 3 * (Q + b) + 2 * e2)) (44 * (P + Q + b + c + e0 + e2))))))

def fin : Bool :=
  allLt 7 (fun P => allLt 7 (fun Q => allLt 7 (fun b => allLt 7 (fun c => allLt 7 (fun e0 =>
    allLt 7 (fun e2 => leaf P Q b c e0 e2))))))

set_option maxRecDepth 100000 in
theorem fin_ok : fin = true := rfl

theorem nodd_add (c S : Nat) (hc : c = 0 ∨ c = 1) : nodd (c + S) = Bool.xor (nodd c) (nodd S) := by
  cases hc with
  | inl h =>
    rw [h, zadd]
    show nodd S = Bool.xor false (nodd S)
    generalize nodd S = q
    cases q <;> rfl
  | inr h =>
    rw [h, Nat.add_comm]
    show (!nodd S) = Bool.xor true (nodd S)
    generalize nodd S = q
    cases q <;> rfl

theorem par_nodd : ∀ a : List Nat, (∀ x, x ∈ a → row x = true) →
    Xi44Tau.par a = nodd (lsumN (fun x => i11 x + i33 x) a)
  | [], _ => rfl
  | x :: a, h => by
    have r := h x (List.Mem.head a)
    have r4 := andR (andR (andR r))
    have hb : (Nat.beq x 11 || Nat.beq x 33) = nodd (i11 x + i33 x) := by
      have e := andL r4
      revert e
      generalize (Nat.beq x 11 || Nat.beq x 33) = u
      generalize nodd (i11 x + i33 x) = v
      cases u <;> cases v <;> intro e <;> first | rfl | cases e
    have hle : i11 x + i33 x = 0 ∨ i11 x + i33 x = 1 := by
      cases hv : Nat.beq (i11 x + i33 x) 0 with
      | true => exact Or.inl (beq_eq hv)
      | false => exact Or.inr (beq_eq (orR (andR r4) hv))
    show Bool.xor (Nat.beq x 11 || Nat.beq x 33) (Xi44Tau.par a) = nodd ((i11 x + i33 x) + lsumN (fun x => i11 x + i33 x) a)
    rw [hb, par_nodd a (fun y hy => h y (List.Mem.tail x hy)), nodd_add _ _ hle]

theorem le6 (P Q b c e0 e2 : Nat) (h : P + Q + b + c + e0 + e2 ≤ 6) :
    P < 7 ∧ Q < 7 ∧ b < 7 ∧ c < 7 ∧ e0 < 7 ∧ e2 < 7 := by
  have t5 : P + Q + b + c + e0 ≤ 6 := Nat.le_trans (Nat.le_add_right _ e2) h
  have t4 : P + Q + b + c ≤ 6 := Nat.le_trans (Nat.le_add_right _ e0) t5
  have t3 : P + Q + b ≤ 6 := Nat.le_trans (Nat.le_add_right _ c) t4
  have t2 : P + Q ≤ 6 := Nat.le_trans (Nat.le_add_right _ b) t3
  exact ⟨Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right P Q) t2),
    Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_left Q P) t2),
    Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_left b _) t3),
    Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_left c _) t4),
    Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_left e0 _) t5),
    Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_left e2 _) h)⟩

/-- **Every balanced tuple of degree 44 and length ≤ 6 has τ = 0.** -/
theorem bal6_tau (a : List Nat) (ha : ∀ x, x ∈ a → x < 44) (hl : a.length ≤ 6) (hb : bal a = true) :
    Xi44Tau.par a = false := by
  have hr : ∀ x, x ∈ a → row x = true := fun x hx => allLt_spec row 44 rows x (ha x hx)
  -- the class counts
  have hcnt : lsumN i1 a + lsumN i3 a + lsumN i11 a + lsumN i33 a + lsumN iE0 a + lsumN iE2 a = a.length := by
    have e : lsumN (fun x => i1 x + i3 x + i11 x + i33 x + iE0 x + iE2 x) a = lsumN (fun _ => 1) a :=
      lsum_congr _ _ a (fun x hx => beq_eq (andL (andR (andR (hr x hx)))))
    have d : lsumN (fun x => i1 x + i3 x + i11 x + i33 x + iE0 x + iE2 x) a
        = lsumN i1 a + lsumN i3 a + lsumN i11 a + lsumN i33 a + lsumN iE0 a + lsumN iE2 a := by
      rw [lsum_add (fun x => i1 x + i3 x + i11 x + i33 x + iE0 x) iE2 a,
        lsum_add (fun x => i1 x + i3 x + i11 x + i33 x) iE0 a,
        lsum_add (fun x => i1 x + i3 x + i11 x) i33 a,
        lsum_add (fun x => i1 x + i3 x) i11 a,
        lsum_add i1 i3 a]
    exact d.symm.trans (e.trans (lsum_one a))
  -- (i) the weight identity
  have hw : lsumN (wT U1) a + (44 * lsumN i1 a + 220 * lsumN i11 a)
      = lsumN (wT U3) a + (44 * lsumN i3 a + 220 * lsumN i33 a) := by
    have e : lsumN (fun x => wT U1 x + (44 * i1 x + 220 * i11 x)) a
        = lsumN (fun x => wT U3 x + (44 * i3 x + 220 * i33 x)) a :=
      lsum_congr _ _ a (fun x hx => beq_eq (andL (hr x hx)))
    rw [lsum_add (wT U1) (fun x => 44 * i1 x + 220 * i11 x) a,
      lsum_add (fun x => 44 * i1 x) (fun x => 220 * i11 x) a, lsum_mul 44 i1 a, lsum_mul 220 i11 a,
      lsum_add (wT U3) (fun x => 44 * i3 x + 220 * i33 x) a,
      lsum_add (fun x => 44 * i3 x) (fun x => 220 * i33 x) a, lsum_mul 44 i3 a, lsum_mul 220 i33 a] at e
    exact e
  have b1 := bal_part a U1 (andL hb)
  have b3 := bal_part a U3 (andR hb)
  rw [ssum_ws] at b1 b3
  have hU : U1.length = U3.length := rfl
  have h2 : 2 * (44 * lsumN i1 a + 220 * lsumN i11 a) = 2 * (44 * lsumN i3 a + 220 * lsumN i33 a) := by
    have e : 2 * (lsumN (wT U1) a + (44 * lsumN i1 a + 220 * lsumN i11 a))
        = 2 * (lsumN (wT U3) a + (44 * lsumN i3 a + 220 * lsumN i33 a)) := congrArg (fun z => 2 * z) hw
    rw [Nat.left_distrib 2 (lsumN (wT U1) a) (44 * lsumN i1 a + 220 * lsumN i11 a),
      Nat.left_distrib 2 (lsumN (wT U3) a) (44 * lsumN i3 a + 220 * lsumN i33 a), b1, b3, hU] at e
    exact lcancel e
  -- (ii) the equation for t = 1
  have t1 : 2 * sm 1 a = 44 * a.length := beq_eq (andL (andL hb))
  have h1 : 2 * (4 * lsumN qq a + (lsumN i1 a + lsumN i33 a) + 3 * (lsumN i3 a + lsumN i11 a) + 2 * lsumN iE2 a)
      = 44 * a.length := by
    have e : lsumN (fun x => (1 * x) % 44) a
        = lsumN (fun x => 4 * qq x + (i1 x + i33 x) + 3 * (i3 x + i11 x) + 2 * iE2 x) a :=
      lsum_congr _ _ a (fun x hx => beq_eq (andL (andR (hr x hx))))
    have d1 : lsumN (fun x => 4 * qq x + (i1 x + i33 x) + 3 * (i3 x + i11 x) + 2 * iE2 x) a
        = 4 * lsumN qq a + (lsumN i1 a + lsumN i33 a) + 3 * (lsumN i3 a + lsumN i11 a) + 2 * lsumN iE2 a := by
      rw [lsum_add (fun x => 4 * qq x + (i1 x + i33 x) + 3 * (i3 x + i11 x)) (fun x => 2 * iE2 x) a,
        lsum_add (fun x => 4 * qq x + (i1 x + i33 x)) (fun x => 3 * (i3 x + i11 x)) a,
        lsum_add (fun x => 4 * qq x) (fun x => i1 x + i33 x) a, lsum_mul 4 qq a, lsum_add i1 i33 a,
        lsum_mul 3 (fun x => i3 x + i11 x) a, lsum_add i3 i11 a, lsum_mul 2 iE2 a]
    rw [← d1, ← e, ← sm_eq 1 a]
    exact t1
  -- parity
  cases hp : Xi44Tau.par a with
  | false => rfl
  | true =>
    exfalso
    have hodd : nodd (lsumN i11 a + lsumN i33 a) = true := by
      rw [← lsum_add i11 i33 a, ← par_nodd a hr]; exact hp
    -- the finite check
    have hL : lsumN i1 a + lsumN i3 a + lsumN i11 a + lsumN i33 a + lsumN iE0 a + lsumN iE2 a ≤ 6 := by
      rw [hcnt]; exact hl
    obtain ⟨cP, cQ, cb, cc, ce0, ce2⟩ := le6 _ _ _ _ _ _ hL
    have lf := allLt_spec _ 7 (allLt_spec _ 7 (allLt_spec _ 7 (allLt_spec _ 7 (allLt_spec _ 7
      (allLt_spec _ 7 fin_ok _ cP) _ cQ) _ cb) _ cc) _ ce0) _ ce2
    have s1 := orR lf (by rw [le_ble hL] <;> rfl)
    have s2 := orR s1 (by rw [hodd] <;> rfl)
    have s3 := orR s2 (by rw [h2, eq_beq] <;> rfl)
    -- the bound Σq < 34
    have hq : lsumN qq a < 34 := by
      cases Nat.lt_or_ge (lsumN qq a) 34 with
      | inl h => exact h
      | inr h =>
        exfalso
        have u1 : 2 * (4 * 34) ≤ 2 * (4 * lsumN qq a) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 4 h)
        have u2 : 2 * (4 * lsumN qq a) ≤ 44 * a.length := by
          rw [← h1]
          have v : 4 * lsumN qq a ≤ 4 * lsumN qq a + (lsumN i1 a + lsumN i33 a) + 3 * (lsumN i3 a + lsumN i11 a)
              + 2 * lsumN iE2 a :=
            Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) (Nat.le_add_right _ _)
          exact Nat.mul_le_mul_left 2 v
        have u3 : 44 * a.length ≤ 44 * 6 := Nat.mul_le_mul_left 44 hl
        have u := Nat.le_trans u1 (Nat.le_trans u2 u3)
        exact absurd u (Nat.not_le_of_gt (ble_gt (rfl : Nat.ble (2 * (4 * 34)) (44 * 6) = false)))
    have s4 := allLt_spec _ 34 s3 _ hq
    have s5 : (!(Nat.beq (2 * (4 * lsumN qq a + (lsumN i1 a + lsumN i33 a) + 3 * (lsumN i3 a + lsumN i11 a)
        + 2 * lsumN iE2 a)) (44 * (lsumN i1 a + lsumN i3 a + lsumN i11 a + lsumN i33 a + lsumN iE0 a
        + lsumN iE2 a)))) = true := s4
    rw [hcnt, h1, eq_beq] at s5
    cases s5

end Xi44Bal6

#print axioms Xi44Bal6.andL
#print axioms Xi44Bal6.andR
#print axioms Xi44Bal6.orR
#print axioms Xi44Bal6.aac
#print axioms Xi44Bal6.zmul
#print axioms Xi44Bal6.zadd
#print axioms Xi44Bal6.smul
#print axioms Xi44Bal6.rcancel
#print axioms Xi44Bal6.lcancel
#print axioms Xi44Bal6.ssum_nil
#print axioms Xi44Bal6.ssum_cons
#print axioms Xi44Bal6.ssum_ws
#print axioms Xi44Bal6.bal_part
#print axioms Xi44Bal6.lsum_add
#print axioms Xi44Bal6.lsum_mul
#print axioms Xi44Bal6.lsum_congr
#print axioms Xi44Bal6.lsum_one
#print axioms Xi44Bal6.sm_eq
#print axioms Xi44Bal6.allLt_spec
#print axioms Xi44Bal6.rows
#print axioms Xi44Bal6.fin_ok
#print axioms Xi44Bal6.nodd_add
#print axioms Xi44Bal6.par_nodd
#print axioms Xi44Bal6.le6
#print axioms Xi44Bal6.bal6_tau
