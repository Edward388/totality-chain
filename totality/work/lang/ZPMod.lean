/-
  lang/ZPMod — products of integer polynomials are commutative and associative coefficientwise, and congruence
  modulo m (NumField.PEqMod) is preserved by multiplication (tool P1c).
    mul_nil_right, mul_cons_right    cf (p []) = 0,  cf (p (b :: q)) k = b cf p k + cf (0 :: p q) k
    mul_comm_cf                      cf (p q) = cf (q p)
    mul_sc_left                      cf ((c p) q) = c cf (p q)
    mul_zero_cons                    cf ((0 :: p) q) k = cf (0 :: p q) k
    mul_assoc_cf                     cf ((a b) c) = cf (a (b c))
    mod_zero_mul, peqmod_mul         coefficients ≡ 0 (mod m) ⇒ products ≡ 0;  a ≡ b ⇒ a w ≡ b w (mod m)
  Lean 4 core plus lang/ZPRed3; proofs by hand, no axioms.
-/
import lang.ZPRed3

namespace ZPMod

open NumField ZPDeg ZPRed

theorem mul_nil_right : ∀ (p : ZP) (k : Nat), cf (mulZ p []) k = 0
  | [], k => cf_nil k
  | c :: p, k => by
    rw [cf_mul_cons]
    cases k with
    | zero =>
      show c * cf [] 0 + 0 = 0
      rw [cf_nil]; lib_int
    | succ k =>
      show c * cf [] (k + 1) + cf (mulZ p []) k = 0
      rw [cf_nil, mul_nil_right p k]; lib_int

theorem mul_cons_right (b : Int) (q : ZP) : ∀ (p : ZP) (k : Nat),
    cf (mulZ p (b :: q)) k = b * cf p k + cf (0 :: mulZ p q) k
  | [], k => by
    show cf [] k = b * cf [] k + cf (0 :: []) k
    cases k with
    | zero => show (0 : Int) = b * 0 + 0; lib_int
    | succ k => show cf [] (k + 1) = b * cf [] (k + 1) + cf [] k; rw [cf_nil, cf_nil]; lib_int
  | c :: p, k => by
    rw [cf_mul_cons]
    cases k with
    | zero =>
      show c * b + 0 = b * c + cf (0 :: mulZ (c :: p) q) 0
      show c * b + 0 = b * c + 0
      lib_int
    | succ k =>
      show c * cf q k + cf (mulZ p (b :: q)) k = b * cf p k + cf (mulZ (c :: p) q) k
      rw [mul_cons_right b q p k, cf_mul_cons]
      cases k with
      | zero =>
        show c * cf q 0 + (b * cf p 0 + 0) = b * cf p 0 + (c * cf q 0 + 0)
        lib_int
      | succ k =>
        show c * cf q (k + 1) + (b * cf p (k + 1) + cf (mulZ p q) k)
          = b * cf p (k + 1) + (c * cf q (k + 1) + cf (mulZ p q) k)
        lib_int

theorem cons0_congr (X Y : ZP) (h : ∀ k, cf X k = cf Y k) : ∀ k, cf (0 :: X) k = cf (0 :: Y) k
  | 0 => rfl
  | k + 1 => h k

theorem mul_comm_cf : ∀ (p q : ZP) (k : Nat), cf (mulZ p q) k = cf (mulZ q p) k
  | [], q, k => (cf_nil k).trans (mul_nil_right q k).symm
  | c :: p, q, k => by
    rw [cf_mul_cons, mul_cons_right, cons0_congr _ _ (mul_comm_cf p q) k]

theorem mul_sc_left (c : Int) (q : ZP) : ∀ (p : ZP) (k : Nat), cf (mulZ (scZ c p) q) k = c * cf (mulZ p q) k
  | [], k => by
    show cf [] k = c * cf [] k
    rw [cf_nil]; lib_int
  | a :: p, k => by
    show cf (mulZ ((c * a) :: scZ c p) q) k = c * cf (mulZ (a :: p) q) k
    rw [cf_mul_cons, cf_mul_cons]
    cases k with
    | zero =>
      show c * a * cf q 0 + 0 = c * (a * cf q 0 + 0)
      lib_int
    | succ k =>
      show c * a * cf q (k + 1) + cf (mulZ (scZ c p) q) k = c * (a * cf q (k + 1) + cf (mulZ p q) k)
      rw [mul_sc_left c q p k]; lib_int

theorem mul_zero_cons (p q : ZP) (k : Nat) : cf (mulZ (0 :: p) q) k = cf (0 :: mulZ p q) k := by
  rw [cf_mul_cons]
  cases k with
  | zero => show 0 * cf q 0 + 0 = 0; lib_int
  | succ k => show 0 * cf q (k + 1) + cf (mulZ p q) k = cf (mulZ p q) k; lib_int

theorem mul_assoc_cf (c : ZP) : ∀ (a b : ZP) (k : Nat), cf (mulZ (mulZ a b) c) k = cf (mulZ a (mulZ b c)) k
  | [], b, k => by
    show cf (mulZ [] c) k = cf [] k
    rfl
  | a0 :: a, b, k => by
    show cf (mulZ (addZ (scZ a0 b) (0 :: mulZ a b)) c) k = cf (mulZ (a0 :: a) (mulZ b c)) k
    rw [cf_mul_addZ, mul_sc_left, mul_zero_cons, cf_mul_cons, cons0_congr _ _ (mul_assoc_cf c a b) k]

theorem mod_zero_mul (m : Int) (w : ZP) : ∀ (b : ZP), (∀ i, Exists fun t : Int => cf b i = m * t) →
    ∀ k, Exists fun t : Int => cf (mulZ b w) k = m * t
  | [], _, k => ⟨0, by rw [show mulZ [] w = [] from rfl, cf_nil]; lib_int⟩
  | c :: b, h, k => by
    rw [cf_mul_cons]
    match h 0 with
    | ⟨t0, ht0⟩ =>
      have hc : c = m * t0 := ht0
      cases k with
      | zero => exact ⟨t0 * cf w 0, by show c * cf w 0 + 0 = _; rw [hc]; lib_int⟩
      | succ k =>
        match mod_zero_mul m w b (fun i => h (i + 1)) k with
        | ⟨t1, ht1⟩ =>
          exact ⟨t0 * cf w (k + 1) + t1, by
            show c * cf w (k + 1) + cf (mulZ b w) k = _
            rw [hc, ht1]; lib_int⟩

/-- **a ≡ b (mod m) ⇒ a w ≡ b w (mod m)**. -/
theorem peqmod_mul (m : Int) (w : ZP) : ∀ (a b : ZP), PEqMod m a b →
    ∀ k, Exists fun t : Int => cf (mulZ a w) k - cf (mulZ b w) k = m * t
  | [], b, h, k =>
    match mod_zero_mul m w b (fun i => match h i with | ⟨t, ht⟩ => ⟨-t, by
        have e : cf [] i - cf b i = m * t := ht
        rw [cf_nil] at e
        exact (by lib_int : cf b i = -(0 - cf b i)).trans (by rw [e]; lib_int)⟩) k with
    | ⟨t, ht⟩ => ⟨-t, by rw [show mulZ [] w = [] from rfl, cf_nil, ht]; lib_int⟩
  | c :: a, [], h, k =>
    match mod_zero_mul m w (c :: a) (fun i => match h i with | ⟨t, ht⟩ => ⟨t, by
        have e : cf (c :: a) i - cf [] i = m * t := ht
        rw [cf_nil] at e
        exact (by lib_int : cf (c :: a) i = cf (c :: a) i - 0).trans e⟩) k with
    | ⟨t, ht⟩ => ⟨t, by rw [show mulZ [] w = [] from rfl, cf_nil, ht]; lib_int⟩
  | c :: a, d :: b, h, k => by
    rw [cf_mul_cons, cf_mul_cons]
    match h 0 with
    | ⟨t0, ht0⟩ =>
      have hc : c - d = m * t0 := ht0
      cases k with
      | zero =>
        exact ⟨t0 * cf w 0, by
          show c * cf w 0 + 0 - (d * cf w 0 + 0) = _
          rw [(by lib_int : c * cf w 0 + 0 - (d * cf w 0 + 0) = (c - d) * cf w 0), hc]; lib_int⟩
      | succ k =>
        match peqmod_mul m w a b (fun i => h (i + 1)) k with
        | ⟨t1, ht1⟩ =>
          exact ⟨t0 * cf w (k + 1) + t1, by
            show c * cf w (k + 1) + cf (mulZ a w) k - (d * cf w (k + 1) + cf (mulZ b w) k) = _
            rw [(by lib_int : c * cf w (k + 1) + cf (mulZ a w) k - (d * cf w (k + 1) + cf (mulZ b w) k)
              = (c - d) * cf w (k + 1) + (cf (mulZ a w) k - cf (mulZ b w) k)), hc, ht1]; lib_int⟩

end ZPMod

#print axioms ZPMod.mul_nil_right
#print axioms ZPMod.mul_cons_right
#print axioms ZPMod.cons0_congr
#print axioms ZPMod.mul_comm_cf
#print axioms ZPMod.mul_sc_left
#print axioms ZPMod.mul_zero_cons
#print axioms ZPMod.mul_assoc_cf
#print axioms ZPMod.mod_zero_mul
#print axioms ZPMod.peqmod_mul
