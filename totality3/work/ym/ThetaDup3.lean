/-
  ym/ThetaDup3 — T45, G78m route (f), part 3: the windows V_p of ThetaDup2.dup_box are partial sums of ϑ₄(y²),
  and alternating tails are bounded by their first term.
    V_sum    V_p = Σ_{c ≤ p} [p + c ≤ 2N] u_c
    V_low    N = p + r:          V_p = T_p(f),   f c = y^{2c²},  T_W(f) = f 0 + 2 Σ_{c=1}^{W} (−1)^c f c
    V_high   N = W + r, p = W + 2r:  V_p = T_W(f)
    tS_split T_{W+n}(f) = T_W(f) + 2 (−1)^{W+1} A_{W+1,n}(f),   A_{m,n} = f_m − f_{m+1} + … (n terms)
    altT_bnd f nonincreasing, f ≥ 0  ⇒  0 ≤ A_{m,n} ≤ f_m
  Lean 4 core only, no axioms.
-/
import ym.ThetaDup2

namespace ThetaDup3

open YMChain LinkIntegral SU2Char HeatPair CgSplit ThetaDup ThetaDup2

variable {R : Type} (K : DetChain.CRing R)

/-- antidiagonal of a function of (a + c, c) -/
theorem anti_sc : ∀ (p : Nat) (G : Nat → Nat → R), anti K (fun a c => G (a + c) c) p = QBinom.sumN K (fun c => G p c) (p + 1)
  | 0, G => by show G 0 0 = K.add K.zero (G 0 0); rw [K.zero_add]
  | p + 1, G => by
    have e : anti K (fun j k => G (j + (k + 1)) (k + 1)) p = QBinom.sumN K (fun c => G (p + 1) (c + 1)) (p + 1) :=
      anti_sc p (fun s c => G (s + 1) (c + 1))
    rw [anti_last K p (fun a c => G (a + c) c), ThetaDup2.sumN_front K (fun c => G (p + 1) c) (p + 1), e]
    exact K.add_comm _ _

/-- the window term as a function of (s, c) = (a + c, c) -/
def uG (y : R) (N s : Nat) : Nat → R
  | 0 => if s ≤ 2 * N then K.one else K.zero
  | c + 1 => if s + (c + 1) ≤ 2 * N then
      K.mul (AltDiff.two K) (K.mul (AltDiff.sg K (c + 1)) (pwR K y (2 * ((c + 1) * (c + 1))))) else K.zero

theorem uW_eq (y : R) (N : Nat) : ∀ a c, uW K y N a c = uG K y N (a + c) c
  | _, 0 => rfl
  | a, c + 1 => by
    show (if a + 2 * (c + 1) ≤ 2 * N then _ else K.zero) = (if a + (c + 1) + (c + 1) ≤ 2 * N then _ else K.zero)
    rw [show a + 2 * (c + 1) = a + (c + 1) + (c + 1) by lib_nat]

theorem V_sum (y : R) (N p : Nat) : V K y N p = QBinom.sumN K (fun c => uG K y N p c) (p + 1) :=
  (anti_ext K _ _ (uW_eq K y N) p).trans (anti_sc K p (fun s c => uG K y N s c))

/-- unconditional term: u 0 = 1, u (c+1) = 2 (−1)^{c+1} y^{2(c+1)²} -/
def uT (y : R) : Nat → R
  | 0 => K.one
  | c + 1 => K.mul (AltDiff.two K) (K.mul (AltDiff.sg K (c + 1)) (pwR K y (2 * ((c + 1) * (c + 1)))))

theorem tS_sum (y : R) : ∀ W, AltDiff.tS K (fun c => pwR K y (2 * (c * c))) W = QBinom.sumN K (uT K y) (W + 1)
  | 0 => by show K.one = K.add K.zero K.one; rw [K.zero_add]
  | W + 1 => by
    show K.add (AltDiff.tS K (fun c => pwR K y (2 * (c * c))) W)
        (K.mul (AltDiff.two K) (K.mul (AltDiff.sg K (W + 1)) (pwR K y (2 * ((W + 1) * (W + 1))))))
      = K.add (QBinom.sumN K (uT K y) (W + 1)) (uT K y (W + 1))
    exact congrArg (fun z => K.add z _) (tS_sum y W)

theorem sumN_ext_lt (f g : Nat → R) : ∀ n, (∀ c, c < n → f c = g c) → QBinom.sumN K f n = QBinom.sumN K g n
  | 0, _ => rfl
  | n + 1, h => by
    show K.add (QBinom.sumN K f n) (f n) = K.add (QBinom.sumN K g n) (g n)
    rw [sumN_ext_lt f g n (fun c hc => h c (Nat.lt_succ_of_lt hc)), h n (Nat.lt_succ_self n)]

/-- inside the window the indicator is 1 -/
theorem uG_in (y : R) (N s : Nat) : ∀ c, s + c ≤ 2 * N → uG K y N s c = uT K y c
  | 0, h => by show (if s ≤ 2 * N then K.one else K.zero) = K.one; exact if_pos h
  | c + 1, h => by
    show (if s + (c + 1) ≤ 2 * N then uT K y (c + 1) else K.zero) = uT K y (c + 1)
    exact if_pos h

/-- outside the window the term is 0 -/
theorem uG_out (y : R) (N s : Nat) : ∀ c, 2 * N + 1 ≤ s + c → uG K y N s c = K.zero
  | 0, h => by
    show (if s ≤ 2 * N then K.one else K.zero) = K.zero
    exact if_neg (not_le_of_succ (2 * N) _ h)
  | c + 1, h => by
    show (if s + (c + 1) ≤ 2 * N then uT K y (c + 1) else K.zero) = K.zero
    exact if_neg (not_le_of_succ (2 * N) _ h)

/-- **left half**: N = p + r ⇒ V_p = T_p(f) -/
theorem V_low (y : R) (p r : Nat) : V K y (p + r) p = AltDiff.tS K (fun c => pwR K y (2 * (c * c))) p := by
  rw [V_sum, tS_sum]
  apply sumN_ext_lt
  intro c hc
  apply uG_in
  apply Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt_succ hc) p)
  rw [show 2 * (p + r) = p + p + 2 * r by lib_nat]
  exact Nat.le_add_right _ _

/-- **right half**: N = W + r, p = W + 2r ⇒ V_p = T_W(f) -/
theorem V_high (y : R) (W r : Nat) : V K y (W + r) (W + 2 * r) = AltDiff.tS K (fun c => pwR K y (2 * (c * c))) W := by
  rw [V_sum, tS_sum, show W + 2 * r + 1 = W + 1 + 2 * r by lib_nat,
    sumN_stab K _ (W + 1) (fun c hc => uG_out K y (W + r) (W + 2 * r) c (by
      rw [show 2 * (W + r) + 1 = W + 2 * r + (W + 1) by lib_nat]
      exact Nat.add_le_add_left hc _)) (2 * r)]
  apply sumN_ext_lt
  intro c hc
  apply uG_in
  rw [show 2 * (W + r) = W + 2 * r + W by lib_nat]
  exact Nat.add_le_add_left (Nat.le_of_lt_succ hc) _

/-- alternating tail A_{m,n} = g m − g (m+1) + … (n terms) -/
def altT (g : Nat → R) (m : Nat) : Nat → R
  | 0 => K.zero
  | n + 1 => K.add (g m) (K.neg (altT g (m + 1) n))

theorem altT_back (g : Nat → R) : ∀ n m, altT K g m (n + 1) = K.add (altT K g m n) (K.mul (AltDiff.sg K n) (g (m + n)))
  | 0, m => by
    show K.add (g m) (K.neg K.zero) = K.add K.zero (K.mul K.one (g m))
    lib_ring
  | n + 1, m => by
    show K.add (g m) (K.neg (altT K g (m + 1) (n + 1)))
      = K.add (K.add (g m) (K.neg (altT K g (m + 1) n))) (K.mul (K.neg (AltDiff.sg K n)) (g (m + (n + 1))))
    rw [altT_back g n (m + 1), show m + (n + 1) = m + 1 + n by lib_nat]
    generalize altT K g (m + 1) n = A
    generalize g (m + 1 + n) = C
    generalize AltDiff.sg K n = T
    generalize g m = D
    lib_ring

/-- **tail split**: T_{W+n}(f) = T_W(f) + 2 (−1)^{W+1} A_{W+1,n}(f) -/
theorem tS_split (f : Nat → R) (W : Nat) : ∀ n, AltDiff.tS K f (W + n)
    = K.add (AltDiff.tS K f W) (K.mul (AltDiff.two K) (K.mul (AltDiff.sg K (W + 1)) (altT K f (W + 1) n)))
  | 0 => by
    show AltDiff.tS K f W = K.add (AltDiff.tS K f W) (K.mul (AltDiff.two K) (K.mul (AltDiff.sg K (W + 1)) K.zero))
    generalize AltDiff.tS K f W = A
    lib_ring
  | n + 1 => by
    show K.add (AltDiff.tS K f (W + n)) (K.mul (AltDiff.two K) (K.mul (AltDiff.sg K (W + n + 1)) (f (W + n + 1))))
      = K.add (AltDiff.tS K f W) (K.mul (AltDiff.two K) (K.mul (AltDiff.sg K (W + 1)) (altT K f (W + 1) (n + 1))))
    rw [tS_split f W n, altT_back K f n (W + 1), show W + n + 1 = W + 1 + n by lib_nat, ThetaDup.sg_add K (W + 1) n]
    generalize AltDiff.tS K f W = A
    generalize altT K f (W + 1) n = B
    generalize f (W + 1 + n) = C
    generalize AltDiff.sg K (W + 1) = S
    generalize AltDiff.sg K n = T
    lib_ring

variable (O : ORing K)

/-- **alternating tail bound**: g nonincreasing and ≥ 0 ⇒ 0 ≤ A_{m,n} ≤ g m -/
theorem altT_bnd (g : Nat → R) (hdec : ∀ c, O.le (g (c + 1)) (g c)) (hnn : ∀ c, O.le K.zero (g c)) :
    ∀ n m, O.le K.zero (altT K g m n) ∧ O.le (altT K g m n) (g m)
  | 0, m => ⟨O.le_refl _, hnn m⟩
  | n + 1, m =>
    have ih := altT_bnd g hdec hnn n (m + 1)
    ⟨AltSum.le_sub K O (g m) _ (O.le_trans _ _ _ ih.2 (hdec m)), AltSum.sub_le K O (g m) _ ih.1⟩

end ThetaDup3

#print axioms ThetaDup3.anti_sc
#print axioms ThetaDup3.uW_eq
#print axioms ThetaDup3.V_sum
#print axioms ThetaDup3.tS_sum
#print axioms ThetaDup3.sumN_ext_lt
#print axioms ThetaDup3.uG_in
#print axioms ThetaDup3.uG_out
#print axioms ThetaDup3.V_low
#print axioms ThetaDup3.V_high
#print axioms ThetaDup3.altT_back
#print axioms ThetaDup3.tS_split
#print axioms ThetaDup3.altT_bnd
