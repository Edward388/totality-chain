/-
  ym/ThetaDup2 — T45, G78m route (f), part 2: the duplication identity on the box [0, 2N] (index i ↔ a = i − N).
    X_i = y^{|i−N|²},  Y_i = (−1)^{i+N} X_i,   xs = (X_0 … X_{2N}),  ys = (Y_0 … Y_{2N}),
    (Σ xs)(Σ ys) = Σ_{p ≤ 2N} (−1)^{p+N} y^{2|p−N|²} V_p,                                       (dup_box)
    V_p = Σ_{a+c=p, a+2c ≤ 2N} w_c (−1)^c y^{2c²}   (w_0 = 1, w_c = 2): a windowed partial sum of ϑ₄(y²).
  Odd antidiagonals cancel (anti_odd), even ones are centred pair sums (anti_even, dsq). Exact, finite.
  Lean 4 core only, no axioms.
-/
import ym.ThetaDup
import ym.ListRow
import ym.QBinom

namespace ThetaDup2

open YMChain LinkIntegral SU2Char HeatPair CgSplit ThetaDup

variable {R : Type} (K : DetChain.CRing R)

/-! ### list and sum helpers -/

theorem co_ge' : ∀ (b : List R) t, b.length ≤ t → co K b t = K.zero
  | [], _, _ => rfl
  | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: b, t + 1, h => co_ge' b t (Nat.le_of_succ_le_succ h)

theorem len_listF' (Z : Nat → R) : ∀ M m, (ListRow.listF Z m M).length = M
  | 0, _ => rfl
  | M + 1, m => congrArg Nat.succ (len_listF' Z M (m + 1))

theorem len_smulL' (c : R) : ∀ p : List R, (SU2Haar.smulL K c p).length = p.length
  | [] => rfl
  | _ :: p => congrArg Nat.succ (len_smulL' c p)

theorem len_addL_le : ∀ (p q : List R) n, p.length ≤ n → q.length ≤ n → (SU2Haar.addL K p q).length ≤ n
  | [], _, _, _, hq => hq
  | _ :: _, [], _, hp, _ => hp
  | _ :: _, _ :: _, 0, hp, _ => absurd hp (Nat.not_succ_le_zero _)
  | _ :: p, _ :: q, n + 1, hp, hq =>
    Nat.succ_le_succ (len_addL_le p q n (Nat.le_of_succ_le_succ hp) (Nat.le_of_succ_le_succ hq))

theorem len_mulL_le : ∀ (p q : List R), (mulL K p q).length ≤ p.length + q.length
  | [], _ => Nat.zero_le _
  | a :: p, q => by
    show (SU2Haar.addL K (SU2Haar.smulL K a q) (K.zero :: mulL K p q)).length ≤ p.length + 1 + q.length
    apply len_addL_le
    · rw [len_smulL']; exact Nat.le_add_left _ _
    · show (mulL K p q).length + 1 ≤ p.length + 1 + q.length
      rw [show p.length + 1 + q.length = p.length + q.length + 1 by lib_nat]
      exact Nat.succ_le_succ (len_mulL_le p q)

theorem le_ex : ∀ (m n : Nat), m ≤ n → ∃ k, n = m + k
  | 0, n, _ => ⟨n, (Nat.zero_add n).symm⟩
  | m + 1, 0, h => absurd h (Nat.not_succ_le_zero m)
  | m + 1, n + 1, h =>
    match le_ex m n (Nat.le_of_succ_le_succ h) with
    | ⟨k, hk⟩ => ⟨k, by rw [hk, show m + 1 + k = m + k + 1 by lib_nat]⟩

theorem dot_const' (c : R) : ∀ (m : Nat) (l : List R), dot K m l (fun _ => c) = K.mul (dot K m l (fun _ => K.one)) c
  | _, [] => by show K.zero = K.mul K.zero c; lib_ring
  | m, x :: l => by
    show K.add (K.mul x c) (dot K (m + 1) l (fun _ => c)) = K.mul (K.add (K.mul x K.one) (dot K (m + 1) l (fun _ => K.one))) c
    rw [dot_const' c (m + 1) l]
    generalize dot K (m + 1) l (fun _ => K.one) = D
    lib_ring

theorem sumN_front (f : Nat → R) : ∀ n, QBinom.sumN K f (n + 1) = K.add (f 0) (QBinom.sumN K (fun i => f (i + 1)) n)
  | 0 => by show K.add K.zero (f 0) = K.add (f 0) K.zero; rw [K.zero_add, DetChain.add_zero']
  | n + 1 => by
    show K.add (QBinom.sumN K f (n + 1)) (f (n + 1)) = K.add (f 0) (K.add (QBinom.sumN K (fun i => f (i + 1)) n) (f (n + 1)))
    rw [sumN_front f n]
    generalize QBinom.sumN K (fun i => f (i + 1)) n = S
    generalize f 0 = A
    generalize f (n + 1) = B
    lib_ring

theorem dot_one : ∀ (L : List R) (m : Nat), dot K m L (fun _ => K.one) = QBinom.sumN K (fun i => co K L i) L.length
  | [], _ => rfl
  | x :: L, m => by
    show K.add (K.mul x K.one) (dot K (m + 1) L (fun _ => K.one)) = QBinom.sumN K (fun i => co K (x :: L) i) (L.length + 1)
    rw [dot_one L (m + 1), sumN_front]
    show K.add (K.mul x K.one) _ = K.add x (QBinom.sumN K (fun i => co K L i) L.length)
    rw [K.mul_comm, K.one_mul]

theorem sumN_stab (g : Nat → R) (B : Nat) (h : ∀ T, B ≤ T → g T = K.zero) : ∀ m, QBinom.sumN K g (B + m) = QBinom.sumN K g B
  | 0 => rfl
  | m + 1 => by
    show K.add (QBinom.sumN K g (B + m)) (g (B + m)) = _
    rw [sumN_stab g B h m, h (B + m) (Nat.le_add_right B m), DetChain.add_zero']

theorem sumN_eo (h : Nat → R) : ∀ m, QBinom.sumN K h (2 * m)
    = K.add (QBinom.sumN K (fun p => h (2 * p)) m) (QBinom.sumN K (fun p => h (2 * p + 1)) m)
  | 0 => by show K.zero = K.add K.zero K.zero; rw [K.zero_add]
  | m + 1 => by
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by lib_nat]
    show K.add (K.add (QBinom.sumN K h (2 * m)) (h (2 * m))) (h (2 * m + 1))
      = K.add (K.add (QBinom.sumN K (fun p => h (2 * p)) m) (h (2 * m))) (K.add (QBinom.sumN K (fun p => h (2 * p + 1)) m) (h (2 * m + 1)))
    rw [sumN_eo h m]
    generalize QBinom.sumN K (fun p => h (2 * p)) m = A
    generalize QBinom.sumN K (fun p => h (2 * p + 1)) m = B
    generalize h (2 * m) = C
    generalize h (2 * m + 1) = D
    lib_ring

theorem sumN_zero : ∀ n, QBinom.sumN K (fun _ => K.zero) n = K.zero
  | 0 => rfl
  | n + 1 => by show K.add (QBinom.sumN K (fun _ => K.zero) n) K.zero = K.zero; rw [sumN_zero n, K.zero_add]

theorem sg_sq (n : Nat) : K.mul (AltDiff.sg K n) (AltDiff.sg K n) = K.one := by
  rw [← sg_add, show n + n = 2 * n by lib_nat, sg_two]

/-! ### the Gaussian box -/

def X (y : R) (N j : Nat) : R := pwR K y (dist j N * dist j N)
def xs (y : R) (N : Nat) : List R := ListRow.listF (X K y N) 0 (2 * N + 1)
def ys (y : R) (N : Nat) : List R := ListRow.listF (fun j => K.mul (AltDiff.sg K (j + N)) (X K y N j)) 0 (2 * N + 1)
def F (y : R) (N j k : Nat) : R := K.mul (co K (xs K y N) j) (co K (ys K y N) k)
/-- outer factor (−1)^{p+N} y^{2|p−N|²} -/
def E (y : R) (N p : Nat) : R := K.mul (AltDiff.sg K (p + N)) (pwR K y (2 * (dist p N * dist p N)))
/-- windowed ϑ₄(y²) term -/
def uW (y : R) (N a : Nat) : Nat → R
  | 0 => if a ≤ 2 * N then K.one else K.zero
  | c + 1 => if a + 2 * (c + 1) ≤ 2 * N then
      K.mul (AltDiff.two K) (K.mul (AltDiff.sg K (c + 1)) (pwR K y (2 * ((c + 1) * (c + 1))))) else K.zero
def V (y : R) (N p : Nat) : R := anti K (fun a c => uW K y N a c) p

theorem lenx (y : R) (N : Nat) : (xs K y N).length = 2 * N + 1 := len_listF' _ _ _
theorem leny (y : R) (N : Nat) : (ys K y N).length = 2 * N + 1 := len_listF' _ _ _

theorem xs_lt (y : R) (N j : Nat) (h : j < 2 * N + 1) : co K (xs K y N) j = X K y N j := by
  show co K (ListRow.listF (X K y N) 0 (2 * N + 1)) j = _
  rw [ListRow.co_listF K _ _ _ _ h, Nat.zero_add]

theorem xs_ge (y : R) (N j : Nat) (h : 2 * N + 1 ≤ j) : co K (xs K y N) j = K.zero :=
  co_ge' K _ j (by rw [lenx]; exact h)

theorem ys_eq (y : R) (N k : Nat) : co K (ys K y N) k = K.mul (AltDiff.sg K (k + N)) (co K (xs K y N) k) := by
  cases Nat.lt_or_ge k (2 * N + 1) with
  | inl h =>
    rw [xs_lt K y N k h]
    show co K (ListRow.listF (fun j => K.mul (AltDiff.sg K (j + N)) (X K y N j)) 0 (2 * N + 1)) k = _
    rw [ListRow.co_listF K _ _ _ _ h, Nat.zero_add]
  | inr h =>
    rw [co_ge' K _ k (by rw [leny]; exact h), xs_ge K y N k h, DetChain.mul_zero]

/-- odd antidiagonals: F k j = −F j k when j + k is odd -/
theorem odd_anti (y : R) (N : Nat) : ∀ j k m, j + k = 2 * m + 1 → F K y N k j = K.neg (F K y N j k) := by
  intro j k m hm
  show K.mul (co K (xs K y N) k) (co K (ys K y N) j) = K.neg (K.mul (co K (xs K y N) j) (co K (ys K y N) k))
  rw [ys_eq, ys_eq]
  have hjk : j + N + (k + N) = 2 * (m + N) + 1 := by
    rw [show j + N + (k + N) = j + k + 2 * N by lib_nat, hm]; lib_nat
  have e1 : K.mul (AltDiff.sg K (j + N)) (AltDiff.sg K (k + N)) = K.neg K.one := by
    rw [← sg_add, hjk]
    show K.neg (AltDiff.sg K (2 * (m + N))) = K.neg K.one
    rw [sg_two]
  have e2 := sg_sq K (k + N)
  generalize AltDiff.sg K (j + N) = A at e1 ⊢
  generalize AltDiff.sg K (k + N) = B at e1 e2 ⊢
  have hA : A = K.neg B := by
    calc A = K.mul (K.mul A B) B := by rw [K.mul_assoc, e2]; lib_ring
      _ = K.neg B := by rw [e1]; lib_ring
  rw [hA]
  lib_ring

theorem not_le_of_succ (n b : Nat) (h : n + 1 ≤ b) : ¬ b ≤ n := fun hle => Nat.not_succ_le_self n (Nat.le_trans h hle)

/-- **centred pair values**: gE F a c = E(a+c) · uW a c -/
theorem gE_eval (y : R) (N : Nat) : ∀ a c, gE K (F K y N) a c = K.mul (E K y N (a + c)) (uW K y N a c)
  | a, 0 => by
    show K.mul (co K (xs K y N) a) (co K (ys K y N) a) = K.mul (E K y N (a + 0)) (if a ≤ 2 * N then K.one else K.zero)
    rw [ys_eq, Nat.add_zero]
    cases Nat.lt_or_ge a (2 * N + 1) with
    | inl h =>
      rw [if_pos (Nat.le_of_lt_succ h), xs_lt K y N a h]
      unfold E X
      generalize dist a N = d
      rw [show 2 * (d * d) = d * d + d * d by lib_nat, GKS.pwR_add]
      generalize pwR K y (d * d) = P
      generalize AltDiff.sg K (a + N) = S
      lib_ring
    | inr h =>
      rw [if_neg (not_le_of_succ (2 * N) a h), xs_ge K y N a h]
      generalize E K y N a = e
      generalize AltDiff.sg K (a + N) = S
      lib_ring
  | a, c + 1 => by
    show K.add (K.mul (co K (xs K y N) a) (co K (ys K y N) (a + 2 * (c + 1))))
        (K.mul (co K (xs K y N) (a + 2 * (c + 1))) (co K (ys K y N) a))
      = K.mul (E K y N (a + (c + 1))) (if a + 2 * (c + 1) ≤ 2 * N then
          K.mul (AltDiff.two K) (K.mul (AltDiff.sg K (c + 1)) (pwR K y (2 * ((c + 1) * (c + 1))))) else K.zero)
    rw [ys_eq, ys_eq]
    cases Nat.lt_or_ge (a + 2 * (c + 1)) (2 * N + 1) with
    | inl h =>
      have ha : a < 2 * N + 1 := Nat.lt_of_le_of_lt (Nat.le_add_right a _) h
      rw [if_pos (Nat.le_of_lt_succ h), xs_lt K y N a ha, xs_lt K y N _ h]
      have s1 : AltDiff.sg K (a + 2 * (c + 1) + N) = AltDiff.sg K (a + N) := by
        rw [show a + 2 * (c + 1) + N = a + N + 2 * (c + 1) by lib_nat, sg_add, sg_two, K.mul_comm, K.one_mul]
      have s2 : AltDiff.sg K (a + (c + 1) + N) = K.mul (AltDiff.sg K (a + N)) (AltDiff.sg K (c + 1)) := by
        rw [show a + (c + 1) + N = a + N + (c + 1) by lib_nat, sg_add]
      have q := dsq a (c + 1) N
      have pp : K.mul (pwR K y (dist a N * dist a N)) (pwR K y (dist (a + 2 * (c + 1)) N * dist (a + 2 * (c + 1)) N))
          = K.mul (pwR K y (2 * (dist (a + (c + 1)) N * dist (a + (c + 1)) N))) (pwR K y (2 * ((c + 1) * (c + 1)))) := by
        rw [← GKS.pwR_add, ← GKS.pwR_add, q]
      have tt := sg_sq K (c + 1)
      unfold E X
      rw [s1, s2]
      generalize pwR K y (dist a N * dist a N) = A at pp ⊢
      generalize pwR K y (dist (a + 2 * (c + 1)) N * dist (a + 2 * (c + 1)) N) = B at pp ⊢
      generalize pwR K y (2 * (dist (a + (c + 1)) N * dist (a + (c + 1)) N)) = C at pp ⊢
      generalize pwR K y (2 * ((c + 1) * (c + 1))) = D at pp ⊢
      generalize AltDiff.sg K (a + N) = S
      generalize AltDiff.sg K (c + 1) = T at tt ⊢
      rw [show K.mul (K.mul (K.mul S T) C) (K.mul (AltDiff.two K) (K.mul T D))
          = K.mul (K.mul (AltDiff.two K) S) (K.mul (K.mul T T) (K.mul C D)) by lib_ring, tt, ← pp]
      unfold AltDiff.two
      lib_ring
    | inr h =>
      rw [if_neg (not_le_of_succ (2 * N) _ h), xs_ge K y N _ h]
      generalize E K y N (a + (c + 1)) = e
      generalize co K (xs K y N) a = Z
      generalize AltDiff.sg K (a + 2 * (c + 1) + N) = S
      generalize AltDiff.sg K (a + N) = S'
      lib_ring

/-- **duplication identity on the box**: (Σ_{|a|≤N} y^{a²}) (Σ_{|b|≤N} (−1)^b y^{b²}) = Σ_{p ≤ 2N} E_p V_p -/
theorem dup_box (y : R) (N : Nat) :
    K.mul (dot K 0 (xs K y N) (fun _ => K.one)) (dot K 0 (ys K y N) (fun _ => K.one))
      = QBinom.sumN K (fun p => K.mul (E K y N p) (V K y N p)) (2 * N + 1) := by
  have h1 := dot_cauchy K (fun _ => K.one) (xs K y N) (ys K y N)
  rw [dot_const' K (dot K 0 (ys K y N) (fun _ => K.one)) 0 (xs K y N)] at h1
  rw [h1, dot_one]
  have hl : (mulL K (xs K y N) (ys K y N)).length ≤ 2 * (2 * N + 1) := by
    have e := len_mulL_le K (xs K y N) (ys K y N)
    rw [lenx, leny, show 2 * N + 1 + (2 * N + 1) = 2 * (2 * N + 1) by lib_nat] at e
    exact e
  have hb : QBinom.sumN K (fun i => co K (mulL K (xs K y N) (ys K y N)) i) (2 * (2 * N + 1))
      = QBinom.sumN K (fun i => co K (mulL K (xs K y N) (ys K y N)) i) (mulL K (xs K y N) (ys K y N)).length := by
    match le_ex _ _ hl with
    | ⟨k, hk⟩ =>
      rw [hk]
      exact sumN_stab K _ _ (fun T hT => co_ge' K _ T hT) k
  rw [← hb, sumN_eo]
  have hodd : QBinom.sumN K (fun p => co K (mulL K (xs K y N) (ys K y N)) (2 * p + 1)) (2 * N + 1) = K.zero := by
    rw [QBinom.sumN_ext K _ (fun _ => K.zero)
      (fun p => (co_mulL K _ _ (2 * p + 1)).trans (anti_odd K p (F K y N) (odd_anti K y N))) (2 * N + 1), sumN_zero]
  rw [hodd, DetChain.add_zero']
  exact QBinom.sumN_ext K _ _ (fun p => (co_mulL K _ _ (2 * p)).trans ((anti_even K p (F K y N)).trans
    ((anti_ext K _ _ (gE_eval K y N) p).trans (anti_diag K (E K y N) (fun a c => uW K y N a c) p)))) (2 * N + 1)

end ThetaDup2

#print axioms ThetaDup2.co_ge'
#print axioms ThetaDup2.len_mulL_le
#print axioms ThetaDup2.le_ex
#print axioms ThetaDup2.dot_const'
#print axioms ThetaDup2.dot_one
#print axioms ThetaDup2.sumN_stab
#print axioms ThetaDup2.sumN_eo
#print axioms ThetaDup2.sg_sq
#print axioms ThetaDup2.ys_eq
#print axioms ThetaDup2.odd_anti
#print axioms ThetaDup2.gE_eval
#print axioms ThetaDup2.dup_box
