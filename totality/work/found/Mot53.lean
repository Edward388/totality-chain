/-
  T333 piece Mot53. found/Mot53 -- the resultant of two polynomials in one variable vanishes at a
  common root (first rung of elimination, toward pushforwards of cycles).

  A polynomial in one variable is its list of coefficients c_0, c_1, ... (uc reads c_k, zero
  beyond the list; evalU is Horner's rule). The Sylvester matrix of f (m + 2 coefficients) and g
  (n + 1 coefficients) has n + m + 1 rows: row r < n holds the coefficients of x^r f, row n + s
  holds those of x^s g (hrow, hg: the polynomial of each row, prefixed by r zeros); its columns are
  col k, entry uc (row r) k (cols). The resultant is the determinant of this matrix (DetNChain
  det). If a is a root of f and of g, the column combination with weights 1, a, a^2, ... is
  sum_k a^k (row r)_k = (row r)(a) = a^r f(a) or a^s g(a) = 0 on every row (comb_eq, U_eval,
  hrow_eval, row_len), and the weight of the first column is 1, so DetNChain.kernel_trivial forces
  the determinant to vanish over a field (res_root).
    * uc, evalU, pw, U, hg, hrow, col, cols, pows, res;
    * uc_nil, U_nil, U_shift, U_eval, comb_eq, eval_zcons, hg_eval, hrow_eval, len_hg, len_hrow,
      hrow_g, le_ex, lt_cancel, len_cols, row_len, nozd, res_root.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Mot52
import DetNChain

namespace Found.Mot53

open DetChain (CRing NoZD mul_zero)
open Found.Mot1 (Fld)

section
variable {R : Type} (K : CRing R)

def uc : List R -> Nat -> R
  | [], _ => K.zero
  | a :: _, 0 => a
  | _ :: l, k + 1 => uc l k

def evalU (a : R) : List R -> R
  | [] => K.zero
  | c :: h => K.add c (K.mul a (evalU a h))

def pw (a : R) : Nat -> R
  | 0 => K.one
  | k + 1 => K.mul a (pw a k)

/-- sum_{j < N} a^(k+j) h_(k+j). -/
def U (a : R) (h : List R) : Nat -> Nat -> R
  | _, 0 => K.zero
  | k, N + 1 => K.add (K.mul (pw K a k) (uc K h k)) (U a h (k + 1) N)

/-- x^r g. -/
def hg : List R -> Nat -> List R
  | g, 0 => g
  | g, r + 1 => hg (K.zero :: g) r

/-- Row r of the Sylvester matrix: x^r f for r < n, then x^s g. -/
def hrow : List R -> List R -> Nat -> Nat -> List R
  | _, g, 0, r => hg K g r
  | f, _, _ + 1, 0 => f
  | f, g, n + 1, r + 1 => hrow (K.zero :: f) g n r

def col (f g : List R) (n k : Nat) : Nat -> R := fun r => uc K (hrow K f g n r) k

def cols (f g : List R) (n : Nat) : Nat -> Nat -> List (Nat -> R)
  | _, 0 => []
  | k, N + 1 => col K f g n k :: cols f g n (k + 1) N

def pows (a : R) : Nat -> Nat -> List R
  | _, 0 => []
  | k, N + 1 => pw K a k :: pows a (k + 1) N

/-- The resultant: the Sylvester determinant of size N. -/
def res (f g : List R) (n N : Nat) : R := DetN.det K N (cols K f g n 0 N)

theorem uc_nil : forall k, uc K ([] : List R) k = K.zero
  | 0 => rfl
  | _ + 1 => rfl

theorem U_nil (a : R) : forall N k, U K a [] k N = K.zero
  | 0, _ => rfl
  | N + 1, k => by
    show K.add (K.mul (pw K a k) (uc K [] k)) (U K a [] (k + 1) N) = K.zero
    rw [uc_nil, mul_zero, U_nil a N (k + 1), K.zero_add]

theorem U_shift (a c : R) (h : List R) : forall N k, U K a (c :: h) (k + 1) N = K.mul a (U K a h k N)
  | 0, _ => (mul_zero K a).symm
  | N + 1, k => by
    show K.add (K.mul (K.mul a (pw K a k)) (uc K h k)) (U K a (c :: h) (k + 1 + 1) N) =
      K.mul a (K.add (K.mul (pw K a k) (uc K h k)) (U K a h (k + 1) N))
    rw [U_shift a c h N (k + 1), K.distrib, K.mul_assoc]

theorem U_eval (a : R) : forall (h : List R) (N : Nat), h.length <= N -> U K a h 0 N = evalU K a h
  | [], N, _ => U_nil K a N 0
  | _ :: _, 0, hl => absurd hl (Nat.not_succ_le_zero _)
  | c :: h, N + 1, hl => by
    show K.add (K.mul K.one c) (U K a (c :: h) (0 + 1) N) = K.add c (K.mul a (evalU K a h))
    rw [K.one_mul, U_shift K a c h N 0, U_eval a h N (Nat.le_of_succ_le_succ hl)]

theorem comb_eq (a : R) (f g : List R) (n : Nat) : forall N k r,
    DetN.comb K (DetN.zipL (pows K a k N) (cols K f g n k N)) r = U K a (hrow K f g n r) k N
  | 0, _, _ => rfl
  | N + 1, k, r => by
    show K.add (K.mul (pw K a k) (col K f g n k r))
        (K.mul K.one (DetN.comb K (DetN.zipL (pows K a (k + 1) N) (cols K f g n (k + 1) N)) r)) =
      K.add (K.mul (pw K a k) (uc K (hrow K f g n r) k)) (U K a (hrow K f g n r) (k + 1) N)
    rw [K.one_mul, comb_eq a f g n N (k + 1) r]
    rfl

theorem eval_zcons (a : R) (h : List R) (e : evalU K a h = K.zero) : evalU K a (K.zero :: h) = K.zero := by
  show K.add K.zero (K.mul a (evalU K a h)) = K.zero
  rw [e, mul_zero, K.zero_add]

theorem hg_eval (a : R) : forall (r : Nat) (g : List R), evalU K a g = K.zero -> evalU K a (hg K g r) = K.zero
  | 0, _, e => e
  | r + 1, g, e => hg_eval a r (K.zero :: g) (eval_zcons K a g e)

theorem hrow_eval (a : R) (g : List R) (eg : evalU K a g = K.zero) :
    forall (n r : Nat) (f : List R), evalU K a f = K.zero -> evalU K a (hrow K f g n r) = K.zero
  | 0, r, _, _ => hg_eval K a r g eg
  | _ + 1, 0, _, ef => ef
  | n + 1, r + 1, f, ef => hrow_eval a g eg n r (K.zero :: f) (eval_zcons K a f ef)

theorem len_hg : forall (r : Nat) (g : List R), (hg K g r).length = r + g.length
  | 0, g => (Nat.zero_add _).symm
  | r + 1, g => by
    show (hg K (K.zero :: g) r).length = r + 1 + g.length
    rw [len_hg r (K.zero :: g), Nat.succ_add]
    rfl

theorem len_hrow (g : List R) : forall (n r : Nat) (f : List R), r < n -> (hrow K f g n r).length = r + f.length
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, f, _ => (Nat.zero_add _).symm
  | n + 1, r + 1, f, h => by
    show (hrow K (K.zero :: f) g n r).length = r + 1 + f.length
    rw [len_hrow g n r (K.zero :: f) (Nat.lt_of_succ_lt_succ h), Nat.succ_add]
    rfl

theorem hrow_g (g : List R) : forall (n s : Nat) (f : List R), hrow K f g n (s + n) = hg K g s
  | 0, _, _ => rfl
  | n + 1, s, f => hrow_g g n s (K.zero :: f)

theorem len_cols (f g : List R) (n : Nat) : forall N k, (cols K f g n k N).length = N
  | 0, _ => rfl
  | N + 1, k => congrArg Nat.succ (len_cols f g n N (k + 1))

end

theorem le_ex (n r : Nat) (h : n <= r) : Exists fun s => r = s + n := by
  induction h with
  | refl => exact Exists.intro 0 (Nat.zero_add n).symm
  | step _ ih =>
    have ⟨s, e⟩ := ih
    exact Exists.intro (s + 1) (by rw [e, Nat.succ_add])

theorem lt_cancel (s t : Nat) : forall n, s + n < t + n -> s < t
  | 0, h => h
  | n + 1, h => lt_cancel s t n (Nat.lt_of_succ_lt_succ h)

section
variable {R : Type} (K : CRing R)

/-- Every row polynomial fits in the N = n + m' + 1 columns. -/
theorem row_len (f g : List R) (n m : Nat) (hf : f.length = m + 2) (hgl : g.length = n + 1) (r : Nat)
    (hr : r < n + (m + 1)) : (hrow K f g n r).length <= n + (m + 1) := by
  cases Nat.lt_or_ge r n with
  | inl h =>
    rw [len_hrow K g n r f h, hf]
    exact Nat.le_trans (Nat.le_of_eq (Nat.succ_add r (m + 1)).symm) (Nat.add_le_add_right h (m + 1))
  | inr h =>
    have ⟨s, e⟩ := le_ex n r h
    rw [e, hrow_g K g n s f, len_hg, hgl]
    have hs : s < m + 1 := by
      rw [e, Nat.add_comm n (m + 1)] at hr
      exact lt_cancel s (m + 1) n hr
    show s + (n + 1) <= n + (m + 1)
    rw [Nat.add_comm n (m + 1), <- Nat.add_assoc, Nat.add_comm s n, Nat.add_assoc]
    rw [Nat.add_comm (m + 1) n]
    exact Nat.add_le_add_left hs n

end

section
variable {R : Type} (F : Fld R)

theorem nozd : NoZD F.toCRing := by
  intro a b h
  cases e : F.beq a F.zero with
  | true => exact Or.inl (F.beq_iff_l a F.zero e)
  | false =>
    apply Or.inr
    have ha : a = F.zero -> False := fun h' => by
      rw [F.beq_iff_r a F.zero h'] at e
      exact Bool.noConfusion e
    have t : F.mul (F.inv a) (F.mul a b) = F.mul (F.inv a) F.zero := by rw [h]
    rw [<- F.mul_assoc, F.mul_comm (F.inv a) a, F.mul_inv a ha, F.one_mul, mul_zero F.toCRing] at t
    exact t

/-- The resultant of f and g vanishes when f and g have a common root a. -/
theorem res_root (a : R) (f g : List R) (n m : Nat) (hf : f.length = m + 2) (hgl : g.length = n + 1)
    (ef : evalU F.toCRing a f = F.zero) (eg : evalU F.toCRing a g = F.zero) :
    res F.toCRing f g n (n + (m + 1)) = F.zero := by
  cases e : F.beq (res F.toCRing f g n (n + (m + 1))) F.zero with
  | true => exact F.beq_iff_l _ _ e
  | false =>
    have hne : res F.toCRing f g n (n + (m + 1)) = F.zero -> False := fun h' => by
      rw [F.beq_iff_r _ _ h'] at e
      exact Bool.noConfusion e
    have hl : ([] ++ col F.toCRing f g n 0 :: cols F.toCRing f g n 1 (n + m)).length = n + m + 1 :=
      congrArg Nat.succ (len_cols F.toCRing f g n (n + m) 1)
    have hAx : forall r, r < n + m + 1 ->
        DetN.comb F.toCRing (DetN.zipL ([] : List R) [] ++ (F.one, col F.toCRing f g n 0) ::
          DetN.zipL (pows F.toCRing a 1 (n + m)) (cols F.toCRing f g n 1 (n + m))) r = F.zero := by
      intro r hr
      have t := comb_eq F.toCRing a f g n (n + m + 1) 0 r
      have t2 : DetN.comb F.toCRing (DetN.zipL (pows F.toCRing a 0 (n + m + 1)) (cols F.toCRing f g n 0 (n + m + 1))) r =
          DetN.comb F.toCRing (DetN.zipL ([] : List R) [] ++ (F.one, col F.toCRing f g n 0) ::
            DetN.zipL (pows F.toCRing a 1 (n + m)) (cols F.toCRing f g n 1 (n + m))) r := rfl
      have hl2 : (hrow F.toCRing f g n r).length <= n + m + 1 := row_len F.toCRing f g n m hf hgl r hr
      rw [<- t2, t, U_eval F.toCRing a _ (n + m + 1) hl2]
      exact hrow_eval F.toCRing a g eg n r f ef
    have k := DetN.kernel_trivial F.toCRing (nozd F) (n + m + 1) [] (cols F.toCRing f g n 1 (n + m))
      (col F.toCRing f g n 0) [] (pows F.toCRing a 1 (n + m)) F.one hl hne hAx
    exact False.elim (F.one_ne_zero k)

end

end Found.Mot53

#print axioms Found.Mot53.uc_nil
#print axioms Found.Mot53.U_nil
#print axioms Found.Mot53.U_shift
#print axioms Found.Mot53.U_eval
#print axioms Found.Mot53.comb_eq
#print axioms Found.Mot53.eval_zcons
#print axioms Found.Mot53.hg_eval
#print axioms Found.Mot53.hrow_eval
#print axioms Found.Mot53.len_hg
#print axioms Found.Mot53.len_hrow
#print axioms Found.Mot53.hrow_g
#print axioms Found.Mot53.len_cols
#print axioms Found.Mot53.le_ex
#print axioms Found.Mot53.lt_cancel
#print axioms Found.Mot53.row_len
#print axioms Found.Mot53.nozd
#print axioms Found.Mot53.res_root
