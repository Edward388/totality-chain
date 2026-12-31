/-
  lib/acc/AccCWCount.lean — T46 shared library (P vs NP cell 5' round 1692, route (u1) step 4): the Chevalley–Warning
  theorem over any finite field F with q elements, in counting form. For polynomials F_1, …, F_r in k variables
  (term lists, AccCWDeg.evalP) with degree bounds d_i and Σ d_i < k, the box sum of the indicator of a common zero
  vanishes in F: Σ_{x ∈ F^k} [F_1(x) = … = F_r(x) = 0] = 0, i.e. the number of common zeros is divisible by the
  characteristic (cw_count). The indicator is the polynomial Π_i (1 − F_i^(q−1)) (sysP, sysP_eval, via
  LibFFCount.ind_zero) of degree ≤ (q − 1) Σ d_i (sysP_deg), and AccCWDeg.poly_sum_zero applies.
    constT, mono_zeros, negP, oneMinus, powPP, evalP_powPP, deg_powPP, deg_mono, sysP, allZ, sysP_eval, sysP_deg,
    lt_mul, cw_count
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccCWMul

namespace LibAccCWCount
open DetChain LibRing LibSum LibSemi LibPoly LibLegSum LibFFCount LibAccCWMulti LibAccCWDeg LibAccCWMul

theorem lt_mul (a k n : Nat) (h : a < k) : a * (n + 1) < k * (n + 1) := by
  have h1 : (a + 1) * (n + 1) ≤ k * (n + 1) := Nat.mul_le_mul_right (n + 1) h
  rw [Nat.succ_mul] at h1
  exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos n)) h1

theorem add_mul' (a b : Nat) : ∀ c, (a + b) * c = a * c + b * c
  | 0 => rfl
  | c + 1 => by
    show (a + b) * c + (a + b) = (a * c + a) + (b * c + b)
    rw [add_mul' a b c]
    generalize a * c = x; generalize b * c = y
    rw [Nat.add_assoc, Nat.add_assoc, ← Nat.add_assoc y a b, Nat.add_comm y a, Nat.add_assoc a y b]

theorem esum_rep : ∀ k : Nat, esum (List.replicate k 0) = 0
  | 0 => rfl
  | k + 1 => by show 0 + esum (List.replicate k 0) = 0; rw [esum_rep k]

theorem len_rep : ∀ k : Nat, (List.replicate k 0).length = k
  | 0 => rfl
  | k + 1 => by show (List.replicate k 0).length + 1 = k + 1; rw [len_rep k]

variable {R : Type} [DecidableEq R] (K : CRing R)

def constT (k : Nat) : R × List Nat := (K.one, List.replicate k 0)

omit [DecidableEq R] in
theorem mono_zeros : ∀ (k : Nat) (xs : List R), mono K (List.replicate k 0) xs = K.one
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | k + 1, a :: xs => by
    show K.mul (pw K a 0) (mono K (List.replicate k 0) xs) = K.one
    rw [mono_zeros k xs]; show K.mul K.one K.one = K.one; lib_ring

def negP (P : List (R × List Nat)) : List (R × List Nat) := P.map (fun t => (K.neg t.1, t.2))

def oneMinus (k : Nat) (P : List (R × List Nat)) : List (R × List Nat) := constT K k :: negP K P

def powPP (k : Nat) (P : List (R × List Nat)) : Nat → List (R × List Nat)
  | 0 => [constT K k]
  | j + 1 => mulPP K P (powPP k P j)

omit [DecidableEq R] in
theorem evalP_const (k : Nat) (xs : List R) : evalP K [constT K k] xs = K.one := by
  show K.add (K.mul K.one (mono K (List.replicate k 0) xs)) K.zero = K.one
  rw [mono_zeros]; lib_ring

omit [DecidableEq R] in
theorem evalP_negP (P : List (R × List Nat)) (xs : List R) : evalP K (negP K P) xs = K.neg (evalP K P xs) := by
  show sum (toSemi K) (fun t => K.mul t.1 (mono K t.2 xs)) (P.map (fun t => (K.neg t.1, t.2))) = _
  rw [sum_map]
  show sum (toSemi K) (fun t => K.mul (K.neg t.1) (mono K t.2 xs)) P = K.neg (sum (toSemi K) (fun t => K.mul t.1 (mono K t.2 xs)) P)
  rw [sum_ext (toSemi K) _ (fun t => K.neg (K.mul t.1 (mono K t.2 xs))) (fun t => by
    generalize t.1 = c; generalize mono K t.2 xs = m; lib_ring) P]
  exact sum_neg K _ P

omit [DecidableEq R] in
theorem evalP_oneMinus (k : Nat) (P : List (R × List Nat)) (xs : List R) :
    evalP K (oneMinus K k P) xs = sub K K.one (evalP K P xs) := by
  show K.add (K.mul K.one (mono K (List.replicate k 0) xs)) (evalP K (negP K P) xs) = _
  rw [mono_zeros, evalP_negP]; show _ = K.add K.one (K.neg (evalP K P xs)); lib_ring

omit [DecidableEq R] in
theorem deg_mono (P : List (R × List Nat)) (k D D' : Nat) (h : DegLe P k D) (hD : D ≤ D') : DegLe P k D' :=
  fun t ht => ⟨(h t ht).1, Nat.le_trans (h t ht).2 hD⟩

omit [DecidableEq R] in
theorem deg_const (k : Nat) : DegLe [constT K k] k 0 := by
  intro t ht
  cases ht with
  | head => exact ⟨len_rep k, by rw [show (constT K k).2 = List.replicate k 0 from rfl, esum_rep]; exact Nat.le_refl 0⟩
  | tail _ h => nomatch h

omit [DecidableEq R] in
theorem deg_negP (P : List (R × List Nat)) (k D : Nat) (h : DegLe P k D) : DegLe (negP K P) k D := by
  induction P with
  | nil => intro t ht; nomatch ht
  | cons a P ih =>
    intro t ht
    cases ht with
    | head => exact h a (List.Mem.head _)
    | tail _ h' => exact ih (fun u hu => h u (List.Mem.tail _ hu)) t h'

omit [DecidableEq R] in
theorem deg_oneMinus (k D : Nat) (P : List (R × List Nat)) (h : DegLe P k D) : DegLe (oneMinus K k P) k D := by
  intro t ht
  cases ht with
  | head => exact deg_mono _ k 0 D (deg_const K k) (Nat.zero_le D) _ (List.Mem.head _)
  | tail _ h' => exact deg_negP K P k D h t h'

omit [DecidableEq R] in
theorem len_of_deg (P : List (R × List Nat)) (k D : Nat) (h : DegLe P k D) : ∀ u, u ∈ P → u.2.length = k :=
  fun u hu => (h u hu).1

omit [DecidableEq R] in
theorem evalP_powPP (k d : Nat) (P : List (R × List Nat)) (hP : DegLe P k d) (xs : List R) :
    ∀ j, evalP K (powPP K k P j) xs = pw K (evalP K P xs) j
  | 0 => evalP_const K k xs
  | j + 1 => by
    show evalP K (mulPP K P (powPP K k P j)) xs = K.mul (pw K (evalP K P xs) j) (evalP K P xs)
    rw [evalP_mul K P k (len_of_deg P k d hP) xs (powPP K k P j)
      (len_of_deg _ k (j * d) (deg_powPP k d P hP j)), evalP_powPP k d P hP xs j]
where
  deg_powPP (k d : Nat) (P : List (R × List Nat)) (hP : DegLe P k d) : ∀ j, DegLe (powPP K k P j) k (j * d)
    | 0 => by rw [Nat.zero_mul]; exact deg_const K k
    | j + 1 => by
      rw [Nat.succ_mul]
      exact deg_mul K P k (j * d) d hP (powPP K k P j) (deg_powPP k d P hP j)

/-- Π_i (1 − F_i^(n+1)) as a term list. -/
def sysP (k n : Nat) : List (List (R × List Nat)) → List (R × List Nat)
  | [] => [constT K k]
  | F :: Fs => mulPP K (oneMinus K k (powPP K k F (n + 1))) (sysP k n Fs)

/-- all F_i vanish at xs. -/
def allZ (xs : List R) : List (List (R × List Nat)) → Bool
  | [] => true
  | F :: Fs => decide (evalP K F xs = K.zero) && allZ xs Fs

/-- degree list Σ d_i. -/
def dsum : List Nat → Nat
  | [] => 0
  | d :: ds => d + dsum ds

/-- the system with degree bounds ds. -/
def SysDeg (k : Nat) : List (List (R × List Nat)) → List Nat → Prop
  | [], [] => True
  | [], _ :: _ => False
  | _ :: _, [] => False
  | F :: Fs, d :: ds => DegLe F k d ∧ SysDeg k Fs ds

omit [DecidableEq R] in
theorem sysP_deg (k n : Nat) : ∀ (Fs : List (List (R × List Nat))) (ds : List Nat), SysDeg k Fs ds →
    DegLe (sysP K k n Fs) k (dsum ds * (n + 1))
  | [], [], _ => by show DegLe [constT K k] k (0 * (n + 1)); rw [Nat.zero_mul]; exact deg_const K k
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | F :: Fs, d :: ds, h => by
    show DegLe (mulPP K (oneMinus K k (powPP K k F (n + 1))) (sysP K k n Fs)) k ((d + dsum ds) * (n + 1))
    rw [add_mul' d (dsum ds) (n + 1), Nat.add_comm (d * (n + 1))]
    have h1 : DegLe (oneMinus K k (powPP K k F (n + 1))) k (d * (n + 1)) := by
      have h2 := evalP_powPP.deg_powPP K k d F h.1 (n + 1)
      rw [Nat.mul_comm] at h2
      exact deg_oneMinus K k _ _ h2
    exact deg_mul K _ k _ _ h1 (sysP K k n Fs) (sysP_deg k n Fs ds h.2)

variable (n : Nat) (hfer : ∀ x, x ≠ K.zero → pw K x (n + 1) = K.one)

omit [DecidableEq R] in
theorem indK_and (a b : Bool) : indK (toSemi K) (a && b) = K.mul (indK (toSemi K) a) (indK (toSemi K) b) := by
  cases a <;> cases b
  · show K.zero = K.mul K.zero K.zero; lib_ring
  · show K.zero = K.mul K.zero K.one; lib_ring
  · show K.zero = K.mul K.one K.zero; lib_ring
  · show K.one = K.mul K.one K.one; lib_ring

include hfer in
theorem sysP_eval (k : Nat) (xs : List R) : ∀ (Fs : List (List (R × List Nat))) (ds : List Nat), SysDeg k Fs ds →
    evalP K (sysP K k n Fs) xs = indK (toSemi K) (allZ K xs Fs)
  | [], [], _ => evalP_const K k xs
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | F :: Fs, d :: ds, h => by
    show evalP K (mulPP K (oneMinus K k (powPP K k F (n + 1))) (sysP K k n Fs)) xs =
      indK (toSemi K) (decide (evalP K F xs = K.zero) && allZ K xs Fs)
    have hO := deg_oneMinus K k _ _ (evalP_powPP.deg_powPP K k d F h.1 (n + 1))
    rw [evalP_mul K _ k (len_of_deg _ k _ hO) xs (sysP K k n Fs)
      (len_of_deg _ k _ (sysP_deg K k n Fs ds h.2)), sysP_eval k xs Fs ds h.2, indK_and,
      evalP_oneMinus, evalP_powPP K k d F h.1 xs (n + 1), ← ind_zero K n hfer (evalP K F xs)]
    exact K.mul_comm _ _

variable (hK : NoZD K) (h10 : K.one ≠ K.zero) (els : List R) (hd : LibPoly.Dist els) (hall : ∀ x, x ∈ els)
  (hlen : els.length = n + 2) (hq : castN K (n + 2) = K.zero)

include hK h10 hd hall hlen hfer hq in
/-- **Chevalley–Warning (counting form, any finite field):** Σ d_i < k ⇒ Σ_{x ∈ F^k} [all F_i(x) = 0] = 0 in F. -/
theorem cw_count (k : Nat) (Fs : List (List (R × List Nat))) (ds : List Nat) (hS : SysDeg k Fs ds)
    (hdeg : dsum ds < k) : lsum K els k (fun xs => indK (toSemi K) (allZ K xs Fs)) = K.zero := by
  rw [← lsum_ext K els k _ _ (fun xs => sysP_eval K n hfer k xs Fs ds hS)]
  apply poly_sum_zero K els hK h10 hd hall n hlen hfer hq k
  intro t ht
  have h := sysP_deg K k n Fs ds hS t ht
  exact ⟨h.1, Nat.lt_of_le_of_lt h.2 (lt_mul _ k n hdeg)⟩

end LibAccCWCount

#print axioms LibAccCWCount.add_mul'
#print axioms LibAccCWCount.lt_mul
#print axioms LibAccCWCount.esum_rep
#print axioms LibAccCWCount.len_rep
#print axioms LibAccCWCount.mono_zeros
#print axioms LibAccCWCount.evalP_const
#print axioms LibAccCWCount.evalP_negP
#print axioms LibAccCWCount.evalP_oneMinus
#print axioms LibAccCWCount.deg_mono
#print axioms LibAccCWCount.deg_const
#print axioms LibAccCWCount.deg_negP
#print axioms LibAccCWCount.deg_oneMinus
#print axioms LibAccCWCount.len_of_deg
#print axioms LibAccCWCount.evalP_powPP
#print axioms LibAccCWCount.sysP_deg
#print axioms LibAccCWCount.indK_and
#print axioms LibAccCWCount.sysP_eval
#print axioms LibAccCWCount.cw_count
