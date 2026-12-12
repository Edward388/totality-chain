/-
  ym/TopShift — T45, G62/G66: the top coefficients of a bond-moving product do not see the bottom of the list.
  For lists P, T with T.length ≤ t + 1,
    cgc (P ++ T) (P ++ T) (t + |P| + |P|) = cgc T T t,
  because cg (j + p) (s + p) (t + 2p) = cg j s t whenever |j − s| ≤ t (cg_shift_p) and the cross terms with
  an index in P lie strictly below the diagonal (Fusion.cg_top). Lean 4 core only, no axioms.
-/
import ym.BondLCBig
import ym.CgDim

namespace TopShift

open YMChain SU2Haar SU2Char Fusion MigdalCone

/-- the Clebsch–Gordan count drops by the top diagonal when the target index goes up by two -/
theorem cg_step : ∀ j s t, j ≤ s + t → s ≤ j + t → cg j s (t + 2) + dl (j + s) t = cg j s t
  | 0, s, t, _, h2 => by
    show dl s (t + 2) + dl (0 + s) t = dl s t
    have hs : s ≤ t := by rw [Nat.zero_add] at h2; exact h2
    rw [SU2Char.dl_lt s (t + 2) (Nat.lt_of_le_of_lt hs (Nat.lt_succ_of_lt (Nat.lt_succ_self t))), Nat.zero_add,
      Nat.zero_add]
  | j + 1, 0, t, h1, _ => by
    show dl (j + 1) (t + 2) + dl (j + 1 + 0) t = dl (j + 1) t
    have hs : j + 1 ≤ t := by rw [Nat.zero_add] at h1; exact h1
    rw [SU2Char.dl_lt (j + 1) (t + 2) (Nat.lt_of_le_of_lt hs (Nat.lt_succ_of_lt (Nat.lt_succ_self t))),
      Nat.zero_add, Nat.add_zero]
  | j + 1, s + 1, t, h1, h2 => by
    show cg j s (t + 2) + dl (s + j + 2) (t + 2) + dl (j + 1 + (s + 1)) t = cg j s t + dl (s + j + 2) t
    have h1' : j ≤ s + t := Nat.le_of_succ_le_succ (Nat.le_trans h1 (Nat.le_of_eq (by lib_nat)))
    have h2' : s ≤ j + t := Nat.le_of_succ_le_succ (Nat.le_trans h2 (Nat.le_of_eq (by lib_nat)))
    have e1 : dl (s + j + 2) (t + 2) = dl (j + s) t := by
      show dl (s + j) t = dl (j + s) t
      rw [Nat.add_comm s j]
    have e2 : j + 1 + (s + 1) = s + j + 2 := by lib_nat
    rw [e1, e2, cg_step j s t h1' h2']

/-- **shift by one on both legs and two on the target** -/
theorem cg_shift (j s t : Nat) (h1 : j ≤ s + t) (h2 : s ≤ j + t) : cg (j + 1) (s + 1) (t + 2) = cg j s t := by
  show cg j s (t + 2) + dl (s + j + 2) (t + 2) = cg j s t
  have e1 : dl (s + j + 2) (t + 2) = dl (j + s) t := by
    show dl (s + j) t = dl (j + s) t
    rw [Nat.add_comm s j]
  rw [e1]
  exact cg_step j s t h1 h2

/-- **shift by p on both legs and 2p on the target** -/
theorem cg_shift_p (j s t : Nat) (h1 : j ≤ s + t) (h2 : s ≤ j + t) :
    ∀ p, cg (j + p) (s + p) (t + p + p) = cg j s t
  | 0 => rfl
  | p + 1 => by
    have a1 : j + p ≤ s + p + (t + p + p) :=
      Nat.le_trans (Nat.add_le_add_right h1 p)
        (Nat.le_trans (Nat.le_add_right (s + t + p) (p + p)) (Nat.le_of_eq (by lib_nat)))
    have a2 : s + p ≤ j + p + (t + p + p) :=
      Nat.le_trans (Nat.add_le_add_right h2 p)
        (Nat.le_trans (Nat.le_add_right (j + t + p) (p + p)) (Nat.le_of_eq (by lib_nat)))
    have e : t + (p + 1) + (p + 1) = t + p + p + 2 := by lib_nat
    rw [e, show j + (p + 1) = j + p + 1 from rfl, show s + (p + 1) = s + p + 1 from rfl,
      cg_shift (j + p) (s + p) (t + p + p) a1 a2, cg_shift_p j s t h1 h2 p]

variable {R : Type} (K : DetChain.CRing R)

theorem dot_append (f : Nat → R) : ∀ (P T : List R) (m : Nat),
    dot K m (P ++ T) f = K.add (dot K m P f) (dot K (m + P.length) T f)
  | [], T, m => by
    show dot K m T f = K.add K.zero (dot K (m + 0) T f)
    rw [Nat.add_zero, K.zero_add]
  | c :: P, T, m => by
    show K.add (K.mul c (f m)) (dot K (m + 1) (P ++ T) f)
      = K.add (K.add (K.mul c (f m)) (dot K (m + 1) P f)) (dot K (m + (P.length + 1)) T f)
    rw [dot_append f P T (m + 1), show m + 1 + P.length = m + (P.length + 1) by lib_nat]
    lib_ring

theorem dot_off (f : Nat → R) : ∀ (T : List R) (m p : Nat), dot K (m + p) T f = dot K m T (fun i => f (i + p))
  | [], _, _ => rfl
  | c :: T, m, p => by
    show K.add (K.mul c (f (m + p))) (dot K (m + p + 1) T f) = K.add (K.mul c (f (m + p))) (dot K (m + 1) T _)
    rw [show m + p + 1 = m + 1 + p by lib_nat, dot_off f T (m + 1) p]

theorem len_app : ∀ (P T : List R), (P ++ T).length = P.length + T.length
  | [], T => (Nat.zero_add _).symm
  | _ :: P, T => by
    show (P ++ T).length + 1 = P.length + 1 + T.length
    rw [len_app P T]; lib_nat

/-- **the top coefficients only see the top segment** -/
theorem cgc_top (P T : List R) (t : Nat) (hT : T.length ≤ t + 1) :
    cgc K (P ++ T) (P ++ T) (t + P.length + P.length) = cgc K T T t := by
  unfold cgc
  have low : ∀ j k, j < P.length → k < P.length + T.length → j + k < t + P.length + P.length := by
    intro j k hj hk
    have g : j + 1 + (k + 1) ≤ P.length + (P.length + T.length) := Nat.add_le_add hj hk
    have g2 : P.length + (P.length + T.length) ≤ (t + P.length + P.length) + 1 :=
      Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left hT _) _) (Nat.le_of_eq (by lib_nat))
    have e : j + 1 + (k + 1) = (j + k + 1) + 1 := by lib_nat
    rw [e] at g
    exact Nat.le_of_succ_le_succ (Nat.le_trans g g2)
  rw [dot_append K _ P T 0]
  have z1 : dot K 0 P (fun j => dot K 0 (P ++ T) (fun k => cN K (cg j k (t + P.length + P.length)))) = K.zero := by
    apply BondLCBig.dot_zero_of K P 0
    intro j _ hj
    apply BondLCBig.dot_zero_of K (P ++ T) 0
    intro k _ hk
    rw [Nat.zero_add] at hj hk
    rw [len_app P T] at hk
    show cN K (cg j k (t + P.length + P.length)) = K.zero
    rw [Fusion.cg_top j k _ (low j k hj hk)]
    rfl
  rw [z1, K.zero_add, dot_off K _ T 0 P.length]
  apply CgDim.dot_ext_lt K _ _ 0 T
  intro a _ ha
  rw [Nat.zero_add] at ha
  show dot K 0 (P ++ T) (fun k => cN K (cg (a + P.length) k (t + P.length + P.length))) = _
  rw [dot_append K _ P T 0]
  have z2 : dot K 0 P (fun k => cN K (cg (a + P.length) k (t + P.length + P.length))) = K.zero := by
    apply BondLCBig.dot_zero_of K P 0
    intro k _ hk
    rw [Nat.zero_add] at hk
    have hj : a + P.length < P.length + T.length := by
      rw [Nat.add_comm a]; exact Nat.add_lt_add_left ha _
    have g := low k (a + P.length) hk hj
    show cN K (cg (a + P.length) k (t + P.length + P.length)) = K.zero
    rw [Fusion.cg_top (a + P.length) k _ (by rw [Nat.add_comm (a + P.length) k]; exact g)]
    rfl
  rw [z2, K.zero_add, dot_off K _ T 0 P.length]
  apply CgDim.dot_ext_lt K _ _ 0 T
  intro b _ hb
  rw [Nat.zero_add] at hb
  have hat : a ≤ t := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le ha hT)
  have hbt : b ≤ t := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hb hT)
  show cN K (cg (a + P.length) (b + P.length) (t + P.length + P.length)) = cN K (cg a b t)
  rw [cg_shift_p a b t (Nat.le_trans hat (Nat.le_add_left t b)) (Nat.le_trans hbt (Nat.le_add_left t a)) P.length]

/-- the coefficient function of an appended list, read above the prefix -/
theorem co_append : ∀ (P T : List R) (i : Nat), HeatPair.co K (P ++ T) (i + P.length) = HeatPair.co K T i
  | [], _, _ => rfl
  | _ :: P, T, i => by
    show HeatPair.co K (P ++ T) (i + P.length) = _
    exact co_append P T i

end TopShift

#print axioms TopShift.cg_step
#print axioms TopShift.cg_shift
#print axioms TopShift.cg_shift_p
#print axioms TopShift.dot_append
#print axioms TopShift.dot_off
#print axioms TopShift.len_app
#print axioms TopShift.cgc_top
#print axioms TopShift.co_append
