/-
  lang/SCLamSum — SC_MAP step S11-B4b-2: Λ is unique on a direct sum of Lefschetz strings (after lang/SCLamUniq,
  one string). Vectors are v s j (string s, position j, top position m_s); L is the truncated shift on every string,
  e_s = E s 0 the primitive vector of string s. If D commutes with L, is extensional, D 0 = 0 and has weight −2 on
  e_s (D e_s lives at positions j′ of strings s′ with 2 j′ + m_s + 2 = m_s′), then D e_s = 0 (kill): L^(m_s+1) e_s = 0,
  so L^(m_s+1) D e_s = 0, and L^(m_s+1) is injective at those positions. For two operators Λ1, Λ2 with
  [L, Λ_i] = H (the same H) and weight −2, D = Λ1 − Λ2 satisfies this, so Λ1 = Λ2 on every L^j e_s (lam_sum_unique).
    Lt, Lv, itS, itL, E, PEq, succ_add', ble_add, ble_false, dich, it_at, it_low, it_zero, it_zf, itS_ext, it_comp, Lv_ext,
    it_ext, it_comm, Lt_sub, beq_eq, kill, lam_sum_unique
  Lean 4 core plus lib/RingTac, lib/IntRing (lib_int), lib/Semi (lib_nat); proofs by hand, no axioms.
-/
import lib.RingTac
import lib.IntRing
import lib.Semi

namespace SCLamSum

/-- the truncated shift on one string with top position m. -/
def Lt (m : Nat) (w : Nat → Int) : Nat → Int
  | 0 => 0
  | j + 1 => cond (Nat.ble (j + 1) m) (w j) 0

/-- L on all strings. -/
def Lv (ms : Nat → Nat) (v : Nat → Nat → Int) : Nat → Nat → Int := fun s => Lt (ms s) (v s)

/-- L^k on one string. -/
def itS (m : Nat) : Nat → (Nat → Int) → Nat → Int
  | 0, w => w
  | k + 1, w => Lt m (itS m k w)

/-- L^k on all strings. -/
def itL (ms : Nat → Nat) : Nat → (Nat → Nat → Int) → Nat → Nat → Int
  | 0, v => v
  | k + 1, v => Lv ms (itL ms k v)

/-- the basis vector at string s, position j. -/
def E (s j : Nat) : Nat → Nat → Int := fun s' j' => cond (Nat.beq s' s && Nat.beq j' j) 1 0

/-- pointwise equality. -/
def PEq (v w : Nat → Nat → Int) : Prop := ∀ s j, v s j = w s j

theorem succ_add' (a : Nat) : ∀ b, a + 1 + b = a + b + 1
  | 0 => rfl
  | b + 1 => congrArg (· + 1) (succ_add' a b)

theorem ble_add : ∀ a r : Nat, Nat.ble a (r + a) = true
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | a + 1, r => ble_add a r

theorem ble_false : ∀ a r : Nat, Nat.ble (a + r + 1) a = false
  | 0, r => by
    show Nat.ble (0 + r + 1) 0 = false
    rfl
  | a + 1, r => by
    rw [succ_add' a r]
    exact ble_false a r

theorem dich : ∀ p m : Nat, Or (Exists fun r => m = p + r) (Exists fun r => p = m + r + 1)
  | 0, m => Or.inl ⟨m, by lib_nat⟩
  | p + 1, m =>
    match dich p m with
    | Or.inl ⟨0, h⟩ => Or.inr ⟨0, (congrArg (fun x => x + 0 + 1) h).symm⟩
    | Or.inl ⟨r + 1, h⟩ => Or.inl ⟨r, h.trans (succ_add' p r).symm⟩
    | Or.inr ⟨r, h⟩ => Or.inr ⟨r + 1, congrArg (· + 1) h⟩

theorem cond_zero : ∀ (b : Bool) (x : Int), x = 0 → cond b x 0 = 0
  | true, _, h => h
  | false, _, _ => rfl

/-- L^k w at position j + k is w j while j + k is in the string. -/
theorem it_at (w : Nat → Int) : ∀ k j r, itS (r + (j + k)) k w (j + k) = w j
  | 0, _, _ => rfl
  | k + 1, j, r => by
    show cond (Nat.ble (j + k + 1) (r + (j + k + 1))) (itS (r + (j + k + 1)) k w (j + k)) 0 = w j
    rw [ble_add]
    show itS (r + (j + k + 1)) k w (j + k) = w j
    rw [show r + (j + k + 1) = r + 1 + (j + k) from (succ_add' r (j + k)).symm]
    exact it_at w k j (r + 1)

/-- L^k w vanishes below position k. -/
theorem it_low (m : Nat) (w : Nat → Int) : ∀ q r, itS m (q + r + 1) w q = 0
  | 0, _ => rfl
  | q + 1, r => by
    show cond (Nat.ble (q + 1) m) (itS m (q + 1 + r) w q) 0 = 0
    rw [succ_add' q r]
    exact cond_zero _ _ (it_low m w q r)

/-- **L^(m+1) = 0 on a string with top position m.** -/
theorem it_zero (m : Nat) (w : Nat → Int) (p : Nat) : itS m (m + 1) w p = 0 :=
  match dich p m with
  | Or.inl ⟨r, h⟩ => by
    rw [show m + 1 = p + r + 1 from congrArg (· + 1) h]
    exact it_low _ w p r
  | Or.inr ⟨r, h⟩ => by
    rw [h]
    show cond (Nat.ble (m + r + 1) m) (itS m m w (m + r)) 0 = 0
    exact (congrArg (fun b => cond b (itS m m w (m + r)) (0 : Int)) (ble_false m r)).trans rfl

theorem it_zf (m : Nat) : ∀ k p, itS m k (fun _ => 0) p = 0
  | 0, _ => rfl
  | _ + 1, 0 => rfl
  | k + 1, p + 1 => cond_zero _ _ (it_zf m k p)

theorem itS_ext (m : Nat) (w w' : Nat → Int) (h : ∀ j, w j = w' j) : ∀ k p, itS m k w p = itS m k w' p
  | 0, p => h p
  | _ + 1, 0 => rfl
  | k + 1, p + 1 => by
    show cond (Nat.ble (p + 1) m) (itS m k w p) 0 = cond (Nat.ble (p + 1) m) (itS m k w' p) 0
    rw [itS_ext m w w' h k p]

theorem it_comp (ms : Nat → Nat) (v : Nat → Nat → Int) : ∀ k s p, itL ms k v s p = itS (ms s) k (v s) p
  | 0, _, _ => rfl
  | _ + 1, _, 0 => rfl
  | k + 1, s, p + 1 => by
    show cond (Nat.ble (p + 1) (ms s)) (itL ms k v s p) 0 = cond (Nat.ble (p + 1) (ms s)) (itS (ms s) k (v s) p) 0
    rw [it_comp ms v k s p]

theorem Lv_ext (ms : Nat → Nat) (v w : Nat → Nat → Int) (h : PEq v w) : PEq (Lv ms v) (Lv ms w)
  | _, 0 => rfl
  | s, p + 1 => by
    show cond (Nat.ble (p + 1) (ms s)) (v s p) 0 = cond (Nat.ble (p + 1) (ms s)) (w s p) 0
    rw [h s p]

theorem it_ext (ms : Nat → Nat) (v w : Nat → Nat → Int) (h : PEq v w) : ∀ k, PEq (itL ms k v) (itL ms k w)
  | 0 => h
  | k + 1 => Lv_ext ms _ _ (it_ext ms v w h k)

theorem it_comm (ms : Nat → Nat) (D : (Nat → Nat → Int) → Nat → Nat → Int)
    (hext : ∀ v w, PEq v w → PEq (D v) (D w)) (hc : ∀ v, PEq (D (Lv ms v)) (Lv ms (D v))) (v : Nat → Nat → Int) :
    ∀ k, PEq (D (itL ms k v)) (itL ms k (D v))
  | 0 => fun _ _ => rfl
  | k + 1 => fun s j => (hc (itL ms k v) s j).trans (Lv_ext ms _ _ (it_comm ms D hext hc v k) s j)

theorem Lt_sub (m : Nat) (a b : Nat → Int) : ∀ p, Lt m (fun j => a j - b j) p = Lt m a p - Lt m b p
  | 0 => by
    show (0 : Int) = 0 - 0
    rfl
  | p + 1 => by
    show cond (Nat.ble (p + 1) m) (a p - b p) 0 = cond (Nat.ble (p + 1) m) (a p) 0 - cond (Nat.ble (p + 1) m) (b p) 0
    cases Nat.ble (p + 1) m with
    | true => rfl
    | false => rfl

theorem beq_eq : ∀ a b : Nat, Nat.beq a b = true → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | a + 1, b + 1, h => congrArg (· + 1) (beq_eq a b h)

/-- **an operator of weight −2 commuting with L kills the primitive vectors.** -/
theorem kill (ms : Nat → Nat) (D : (Nat → Nat → Int) → Nat → Nat → Int)
    (hext : ∀ v w, PEq v w → PEq (D v) (D w)) (h0 : PEq (D (fun _ _ => 0)) (fun _ _ => 0))
    (hc : ∀ v, PEq (D (Lv ms v)) (Lv ms (D v))) (s : Nat)
    (hw : ∀ s' j', Or (2 * j' + ms s + 2 = ms s') (D (E s 0) s' j' = 0)) : ∀ s' j', D (E s 0) s' j' = 0 := by
  have hz : PEq (itL ms (ms s + 1) (E s 0)) (fun _ _ => 0) := fun s' p => by
    rw [it_comp]
    cases hb : Nat.beq s' s with
    | false =>
      have e : E s 0 s' = fun _ => 0 := by
        exact congrArg (fun b => fun j' : Nat => cond (b && Nat.beq j' 0) (1 : Int) 0) hb
      rw [e]
      exact it_zf _ _ p
    | true =>
      have e := beq_eq s' s hb
      rw [e]
      exact it_zero _ _ p
  have hu : PEq (itL ms (ms s + 1) (D (E s 0))) (fun _ _ => 0) := fun s' p =>
    ((it_comm ms D hext hc (E s 0) (ms s + 1) s' p).symm.trans (hext _ _ hz s' p)).trans (h0 s' p)
  intro s' j'
  cases hw s' j' with
  | inr h => exact h
  | inl h =>
    have e1 := hu s' (j' + (ms s + 1))
    rw [it_comp] at e1
    rw [show ms s' = j' + 1 + (j' + (ms s + 1)) from h.symm.trans (by lib_nat), it_at] at e1
    exact e1

/-- **Λ is unique on a direct sum of Lefschetz strings.** -/
theorem lam_sum_unique (ms : Nat → Nat) (H Λ1 Λ2 : (Nat → Nat → Int) → Nat → Nat → Int)
    (hext1 : ∀ v w, PEq v w → PEq (Λ1 v) (Λ1 w)) (hext2 : ∀ v w, PEq v w → PEq (Λ2 v) (Λ2 w))
    (h01 : PEq (Λ1 (fun _ _ => 0)) (fun _ _ => 0)) (h02 : PEq (Λ2 (fun _ _ => 0)) (fun _ _ => 0))
    (hc1 : ∀ v s j, Lv ms (Λ1 v) s j - Λ1 (Lv ms v) s j = H v s j)
    (hc2 : ∀ v s j, Lv ms (Λ2 v) s j - Λ2 (Lv ms v) s j = H v s j)
    (hw1 : ∀ s s' j', Or (2 * j' + ms s + 2 = ms s') (Λ1 (E s 0) s' j' = 0))
    (hw2 : ∀ s s' j', Or (2 * j' + ms s + 2 = ms s') (Λ2 (E s 0) s' j' = 0)) :
    ∀ s k, PEq (Λ1 (itL ms k (E s 0))) (Λ2 (itL ms k (E s 0))) := by
  let D : (Nat → Nat → Int) → Nat → Nat → Int := fun v s j => Λ1 v s j - Λ2 v s j
  have hext : ∀ v w, PEq v w → PEq (D v) (D w) := fun v w h s j => by
    show Λ1 v s j - Λ2 v s j = Λ1 w s j - Λ2 w s j
    rw [hext1 v w h s j, hext2 v w h s j]
  have h0 : PEq (D (fun _ _ => 0)) (fun _ _ => 0) := fun s j => by
    show Λ1 (fun _ _ => 0) s j - Λ2 (fun _ _ => 0) s j = 0
    exact (congrArg (· - Λ2 (fun _ _ => 0) s j) (h01 s j)).trans ((congrArg (fun x => (0 : Int) - x) (h02 s j)).trans rfl)
  have hc : ∀ v, PEq (D (Lv ms v)) (Lv ms (D v)) := fun v s j => by
    show Λ1 (Lv ms v) s j - Λ2 (Lv ms v) s j = Lt (ms s) (fun j => Λ1 v s j - Λ2 v s j) j
    rw [Lt_sub]
    have e1 := hc1 v s j
    have e2 := hc2 v s j
    show Λ1 (Lv ms v) s j - Λ2 (Lv ms v) s j = Lv ms (Λ1 v) s j - Lv ms (Λ2 v) s j
    calc Λ1 (Lv ms v) s j - Λ2 (Lv ms v) s j
        = (Lv ms (Λ1 v) s j - Lv ms (Λ2 v) s j)
          - ((Lv ms (Λ1 v) s j - Λ1 (Lv ms v) s j) - (Lv ms (Λ2 v) s j - Λ2 (Lv ms v) s j)) := by lib_int
      _ = (Lv ms (Λ1 v) s j - Lv ms (Λ2 v) s j) - (H v s j - H v s j) := by rw [e1, e2]
      _ = Lv ms (Λ1 v) s j - Lv ms (Λ2 v) s j := by lib_int
  intro s k s' j
  have hw : ∀ s' j', Or (2 * j' + ms s + 2 = ms s') (D (E s 0) s' j' = 0) := fun s' j' =>
    match hw1 s s' j', hw2 s s' j' with
    | Or.inl h, _ => Or.inl h
    | Or.inr _, Or.inl h => Or.inl h
    | Or.inr a, Or.inr b => Or.inr (by
        show Λ1 (E s 0) s' j' - Λ2 (E s 0) s' j' = 0
        exact (congrArg (· - Λ2 (E s 0) s' j') a).trans ((congrArg (fun x => (0 : Int) - x) b).trans rfl))
  have hk := kill ms D hext h0 hc s hw
  have e := it_comm ms D hext hc (E s 0) k s' j
  rw [it_comp] at e
  have hz : itS (ms s') k (D (E s 0) s') j = 0 :=
    (itS_ext (ms s') _ (fun _ => 0) (hk s') k j).trans (it_zf _ k j)
  have e3 : Λ1 (itL ms k (E s 0)) s' j - Λ2 (itL ms k (E s 0)) s' j = 0 := e.trans hz
  calc Λ1 (itL ms k (E s 0)) s' j
      = (Λ1 (itL ms k (E s 0)) s' j - Λ2 (itL ms k (E s 0)) s' j) + Λ2 (itL ms k (E s 0)) s' j := by lib_int
    _ = 0 + Λ2 (itL ms k (E s 0)) s' j := by rw [e3]
    _ = Λ2 (itL ms k (E s 0)) s' j := by lib_int

end SCLamSum

#print axioms SCLamSum.succ_add'
#print axioms SCLamSum.ble_add
#print axioms SCLamSum.ble_false
#print axioms SCLamSum.dich
#print axioms SCLamSum.it_at
#print axioms SCLamSum.it_low
#print axioms SCLamSum.it_zero
#print axioms SCLamSum.it_zf
#print axioms SCLamSum.itS_ext
#print axioms SCLamSum.it_comp
#print axioms SCLamSum.Lv_ext
#print axioms SCLamSum.it_ext
#print axioms SCLamSum.it_comm
#print axioms SCLamSum.Lt_sub
#print axioms SCLamSum.beq_eq
#print axioms SCLamSum.kill
#print axioms SCLamSum.lam_sum_unique
