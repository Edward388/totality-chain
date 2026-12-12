/-
  hodge/MailletLin.lean — T41 cycle 1706 (goal G849): integer linear algebra on lists for Maillet-type certificates.
  If every row of A has length n and the rows of B combine the rows of A to d times the identity (d ≠ 0),
  then A g = 0 with |g| = n forces g = 0. Lean 4 core, hand proofs, no axioms.
-/
import lib.IntRing

namespace MailletLin
open LibInt

/-- Dot product (truncated to the shorter list). -/
def dot : List Int → List Int → Int
  | [], _ => 0
  | _ :: _, [] => 0
  | a :: as, b :: bs => a * b + dot as bs

/-- Componentwise sum (truncated). -/
def addV : List Int → List Int → List Int
  | [], _ => []
  | _ :: _, [] => []
  | a :: as, b :: bs => (a + b) :: addV as bs

/-- Scalar multiple. -/
def smul (c : Int) : List Int → List Int
  | [] => []
  | a :: as => (c * a) :: smul c as

/-- Zero vector of length n. -/
def zeros : Nat → List Int
  | 0 => []
  | n + 1 => 0 :: zeros n

/-- Linear combination Σ c_i r_i of rows (zero vector of length n when one list ends). -/
def lc (n : Nat) : List Int → List (List Int) → List Int
  | [], _ => zeros n
  | _ :: _, [] => zeros n
  | c :: cs, r :: rs => addV (smul c r) (lc n cs rs)

/-- Matrix–vector product, row by row. -/
def mv : List (List Int) → List Int → List Int
  | [], _ => []
  | r :: rs, g => dot r g :: mv rs g

/-- Rows of B · A, each as a linear combination of the rows of A. -/
def lcs (n : Nat) : List (List Int) → List (List Int) → List (List Int)
  | [], _ => []
  | b :: bs, A => lc n b A :: lcs n bs A

/-- Prepend a zero column. -/
def shift : List (List Int) → List (List Int)
  | [] => []
  | r :: rs => (0 :: r) :: shift rs

/-- d times the n × n identity. -/
def sid (d : Int) : Nat → List (List Int)
  | 0 => []
  | n + 1 => (d :: zeros n) :: shift (sid d n)

/-- Every row has length n (Boolean, for rfl certificates). -/
def allLen (n : Nat) : List (List Int) → Bool
  | [] => true
  | r :: rs => Nat.beq r.length n && allLen n rs

theorem beq_eq : ∀ a b : Nat, Nat.beq a b = true → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | a + 1, b + 1, h => congrArg (· + 1) (beq_eq a b h)

theorem and_left : ∀ {x y : Bool}, (x && y) = true → x = true
  | true, _, _ => rfl
  | false, _, h => Bool.noConfusion h

theorem and_right : ∀ {x y : Bool}, (x && y) = true → y = true
  | true, _, h => h
  | false, _, h => Bool.noConfusion h

theorem len_addV : ∀ u v : List Int, u.length = v.length → (addV u v).length = u.length
  | [], _, _ => rfl
  | _ :: _, [], h => Nat.noConfusion h
  | _ :: as, _ :: bs, h => congrArg (· + 1) (len_addV as bs (Nat.succ.inj h))

theorem len_smul (c : Int) : ∀ v : List Int, (smul c v).length = v.length
  | [] => rfl
  | _ :: as => congrArg (· + 1) (len_smul c as)

theorem len_zeros : ∀ n : Nat, (zeros n).length = n
  | 0 => rfl
  | n + 1 => congrArg (· + 1) (len_zeros n)

theorem len_lc (n : Nat) : ∀ (b : List Int) (A : List (List Int)), allLen n A = true → (lc n b A).length = n
  | [], _, _ => len_zeros n
  | _ :: _, [], _ => len_zeros n
  | c :: cs, r :: rs, h => by
    have hr : r.length = n := beq_eq _ _ (and_left h)
    have ih := len_lc n cs rs (and_right h)
    show (addV (smul c r) (lc n cs rs)).length = n
    rw [len_addV _ _ (by rw [len_smul, hr, ih]), len_smul, hr]

theorem dot_addV : ∀ u v g : List Int, u.length = v.length → dot (addV u v) g = dot u g + dot v g
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => Nat.noConfusion h
  | _ :: _, [], _, h => Nat.noConfusion h
  | _ :: _, _ :: _, [], _ => rfl
  | a :: as, b :: bs, x :: xs, h => by
    show (a + b) * x + dot (addV as bs) xs = (a * x + dot as xs) + (b * x + dot bs xs)
    rw [dot_addV as bs xs (Nat.succ.inj h)]
    generalize dot as xs = P
    generalize dot bs xs = Q
    lib_int

theorem dot_smul (c : Int) : ∀ v g : List Int, dot (smul c v) g = c * dot v g
  | [], _ => by show (0 : Int) = c * 0; lib_int
  | _ :: _, [] => by show (0 : Int) = c * 0; lib_int
  | a :: as, x :: xs => by
    show c * a * x + dot (smul c as) xs = c * (a * x + dot as xs)
    rw [dot_smul c as xs]
    generalize dot as xs = P
    lib_int

theorem dot_zeros_left : ∀ (n : Nat) (g : List Int), dot (zeros n) g = 0
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, x :: xs => by
    show 0 * x + dot (zeros n) xs = 0
    rw [dot_zeros_left n xs]
    lib_int

theorem dot_zeros_right : ∀ (n : Nat) (b : List Int), dot b (zeros n) = 0
  | 0, [] => rfl
  | 0, _ :: _ => rfl
  | _ + 1, [] => rfl
  | n + 1, c :: cs => by
    show c * 0 + dot cs (zeros n) = 0
    rw [dot_zeros_right n cs]
    lib_int

/-- Key identity: b · (A g) = (Σ b_i A_i) · g. -/
theorem dot_mv (n : Nat) : ∀ (b : List Int) (A : List (List Int)) (g : List Int),
    allLen n A = true → dot b (mv A g) = dot (lc n b A) g
  | [], _, g, _ => (dot_zeros_left n g).symm
  | _ :: _, [], g, _ => (dot_zeros_left n g).symm
  | c :: cs, r :: rs, g, h => by
    have hr : r.length = n := beq_eq _ _ (and_left h)
    have hl := len_lc n cs rs (and_right h)
    show c * dot r g + dot cs (mv rs g) = dot (addV (smul c r) (lc n cs rs)) g
    rw [dot_addV _ _ g (by rw [len_smul, hr, hl]), dot_smul, dot_mv n cs rs g (and_right h)]

theorem mv_mv (n : Nat) (A : List (List Int)) (g : List Int) (hA : allLen n A = true) :
    ∀ B : List (List Int), mv B (mv A g) = mv (lcs n B A) g
  | [] => rfl
  | b :: bs => by
    show dot b (mv A g) :: mv bs (mv A g) = dot (lc n b A) g :: mv (lcs n bs A) g
    rw [dot_mv n b A g hA, mv_mv n A g hA bs]

theorem mv_shift : ∀ (S : List (List Int)) (x : Int) (xs : List Int), mv (shift S) (x :: xs) = mv S xs
  | [], _, _ => rfl
  | r :: rs, x, xs => by
    show (0 * x + dot r xs) :: mv (shift rs) (x :: xs) = dot r xs :: mv rs xs
    rw [mv_shift rs x xs]
    have : 0 * x + dot r xs = dot r xs := by generalize dot r xs = P; lib_int
    rw [this]

theorem mv_sid (d : Int) : ∀ (n : Nat) (g : List Int), g.length = n → mv (sid d n) g = smul d g
  | 0, [], _ => rfl
  | 0, _ :: _, h => Nat.noConfusion h
  | _ + 1, [], h => Nat.noConfusion h
  | n + 1, x :: xs, h => by
    show (d * x + dot (zeros n) xs) :: mv (shift (sid d n)) (x :: xs) = (d * x) :: smul d xs
    rw [dot_zeros_left, mv_shift, mv_sid d n xs (Nat.succ.inj h)]
    have : d * x + 0 = d * x := by lib_int
    rw [this]

theorem mv_zeros (m : Nat) : ∀ B : List (List Int), mv B (zeros m) = zeros B.length
  | [] => rfl
  | b :: bs => by
    show dot b (zeros m) :: mv bs (zeros m) = 0 :: zeros bs.length
    rw [dot_zeros_right, mv_zeros m bs]

theorem smul_zero (d : Int) (hd : d ≠ 0) : ∀ (g : List Int) (k : Nat), smul d g = zeros k → g = zeros g.length
  | [], _, _ => rfl
  | x :: xs, 0, h => by
    have h' : (d * x) :: smul d xs = [] := h
    nomatch h'
  | x :: xs, k + 1, h => by
    have h1 : d * x = 0 := List.cons.inj h |>.1
    have h2 : smul d xs = zeros k := List.cons.inj h |>.2
    have hx : x = 0 := by
      cases int_noZD d x h1 with
      | inl h => exact absurd h hd
      | inr h => exact h
    show x :: xs = 0 :: zeros xs.length
    rw [hx, smul_zero d hd xs k h2]
    rw [len_zeros]

/-- **Certificate lemma.** If the rows of B combine the rows of A (all of length n) to d · I with d ≠ 0,
    then every g of length n with A g = 0 is zero. -/
theorem kernel_zero (n : Nat) (d : Int) (hd : d ≠ 0) (A B : List (List Int))
    (hA : allLen n A = true) (hc : lcs n B A = sid d n)
    (g : List Int) (hg : g.length = n) (h0 : mv A g = zeros A.length) : g = zeros n := by
  have h1 : mv B (mv A g) = smul d g := by rw [mv_mv n A g hA, hc, mv_sid d n g hg]
  rw [h0, mv_zeros] at h1
  have h2 := smul_zero d hd g B.length h1.symm
  rw [hg] at h2
  exact h2

end MailletLin

#print axioms MailletLin.beq_eq
#print axioms MailletLin.and_left
#print axioms MailletLin.len_addV
#print axioms MailletLin.len_smul
#print axioms MailletLin.len_zeros
#print axioms MailletLin.dot_zeros_left
#print axioms MailletLin.len_lc
#print axioms MailletLin.dot_addV
#print axioms MailletLin.dot_smul
#print axioms MailletLin.dot_mv
#print axioms MailletLin.mv_mv
#print axioms MailletLin.mv_sid
#print axioms MailletLin.mv_zeros
#print axioms MailletLin.smul_zero
#print axioms MailletLin.kernel_zero
