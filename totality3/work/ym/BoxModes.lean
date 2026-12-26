/-
  ym/BoxModes — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 10): the modes of a periodic box of side 2h in three
  dimensions, sorted into shells, and their Gaussian loss.
  In one direction the index k runs over 0, 1, 1, 2, 2, …, h−1, h−1, h (the momenta ±k together, h once).  A mode is a triple (a, b, c) of
  such indices, its mass is s_a² + s_b² + s_c² (ym/ModeMass), and its shell is j = max(a, b, c).
    len_sh    the shell j ≥ 1 has at most 24 j² + 2 ≤ 26 j² members
    cube_eq   **a product over all (2h)³ modes = the factor of the mode (0,0,0) times the product over the shells 1, …, h**
    loss      **3 ∏' dt(4T) ≤ 16 (∏' dt(2T))² over all modes other than (0,0,0), for T ≥ 2h**, for every h
  This is a statement on the numbers s_k.  That they are the masses of the lattice Laplacian of the box (Fourier modes), and that the
  sequence s exists, is not proved here.  Over every ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.ModeMass

namespace BoxModes

open YMChain QBinom UVRec GaussLoss GaussSum ModeMass
open SU2Char (cN)

variable {R : Type} (K : DetChain.CRing R)

/-! ## lists of triples -/

def li {A B : Type} (f : A → List B) : List A → List B
  | [] => []
  | a :: l => f a ++ li f l

def tri {A B : Type} (F : A → A → A → B) (X Y Z : List A) : List B := li (fun a => li (fun b => mp (fun c => F a b c) Z) Y) X

theorem mem_li {A B : Type} (f : A → List B) (P : B → Prop) : ∀ l : List A, (∀ a, a ∈ l → ∀ b, b ∈ f a → P b) → ∀ b, b ∈ li f l → P b
  | [], _, _, m => nomatch m
  | a :: l, h, b, m => by
    cases TorusComb.mem_ap b (li f l) (f a) m with
    | inl x => exact h a (List.Mem.head _) b x
    | inr x => exact mem_li f P l (fun c hc => h c (List.Mem.tail _ hc)) b x

theorem mem_tri {A B : Type} (F : A → A → A → B) (P : B → Prop) (X Y Z : List A) (h : ∀ a, a ∈ X → ∀ b, b ∈ Y → ∀ c, c ∈ Z → P (F a b c)) : ∀ d, d ∈ tri F X Y Z → P d :=
  mem_li _ P X (fun a ha => mem_li _ P Y (fun b hb => mem_mp _ P Z (fun c hc => h a ha b hb c hc)))

theorem ln {A : Type} (l' : List A) : ∀ l : List A, (l ++ l').length = l.length + l'.length
  | [] => (Nat.zero_add _).symm
  | a :: l => by
    show (l ++ l').length + 1 = l.length + 1 + l'.length
    rw [ln l' l]
    lib_nat

theorem len_li {A B : Type} (f : A → List B) (n : Nat) : ∀ l : List A, (∀ a, (f a).length = n) → (li f l).length = l.length * n
  | [], _ => (Nat.zero_mul n).symm
  | a :: l, h => by
    show (f a ++ li f l).length = (l.length + 1) * n
    rw [ln, h a, len_li f n l h]
    lib_nat

theorem len_tri {A B : Type} (F : A → A → A → B) (X Y Z : List A) : (tri F X Y Z).length = X.length * (Y.length * Z.length) :=
  len_li _ _ X (fun _ => len_li _ _ Y (fun _ => len_mp _ Z))

theorem li_app {A B : Type} (f : A → List B) (l' : List A) : ∀ l : List A, li f (l ++ l') = li f l ++ li f l'
  | [] => rfl
  | a :: l => by
    show f a ++ li f (l ++ l') = (f a ++ li f l) ++ li f l'
    rw [li_app f l' l]
    have as : ∀ x y z : List B, x ++ (y ++ z) = (x ++ y) ++ z := fun x y z => by
      induction x with
      | nil => rfl
      | cons w x ih => exact congrArg (w :: ·) ih
    exact as _ _ _

theorem mp_app {A B : Type} (f : A → B) (l' : List A) : ∀ l : List A, mp f (l ++ l') = mp f l ++ mp f l'
  | [] => rfl
  | a :: l => congrArg (f a :: ·) (mp_app f l' l)

section
variable {A B : Type} (F : A → A → A → B) (g : B → R)

theorem pr_li (f : A → List B) : ∀ l : List A, pr K g (li f l) = pr K (fun a => pr K g (f a)) l
  | [] => rfl
  | a :: l => by
    show pr K g (f a ++ li f l) = K.mul (pr K g (f a)) (pr K (fun a => pr K g (f a)) l)
    rw [pr_app, pr_li f l]

theorem pr_mul (x y z : A → R) (h : ∀ a, z a = K.mul (x a) (y a)) : ∀ l : List A, pr K z l = K.mul (pr K x l) (pr K y l)
  | [] => (K.one_mul _).symm
  | a :: l => by
    show K.mul (z a) (pr K z l) = K.mul (K.mul (x a) (pr K x l)) (K.mul (y a) (pr K y l))
    rw [h a, pr_mul x y z h l]
    lib_ring

theorem t1 (X X' Y Z : List A) : pr K g (tri F (X ++ X') Y Z) = K.mul (pr K g (tri F X Y Z)) (pr K g (tri F X' Y Z)) := by
  unfold tri
  rw [li_app, pr_app]

theorem t2 (X Y Y' Z : List A) : pr K g (tri F X (Y ++ Y') Z) = K.mul (pr K g (tri F X Y Z)) (pr K g (tri F X Y' Z)) := by
  unfold tri
  rw [pr_li, pr_li, pr_li]
  exact pr_mul K _ _ _ (fun a => by rw [li_app, pr_app]) X

theorem t3 (X Y Z Z' : List A) : pr K g (tri F X Y (Z ++ Z')) = K.mul (pr K g (tri F X Y Z)) (pr K g (tri F X Y Z')) := by
  unfold tri
  rw [pr_li, pr_li, pr_li]
  exact pr_mul K _ _ _ (fun a => by
    rw [pr_li, pr_li, pr_li]
    exact pr_mul K _ _ _ (fun b => by rw [mp_app, pr_app]) Y) X

end

/-! ## the shells -/

section
variable (h : Nat)

/-- the indices ±j -/
def en (j : Nat) : List Nat := match Nat.beq j h with
  | true => [j]
  | false => [j, j]

/-- the indices up to j -/
def up : Nat → List Nat
  | 0 => [0]
  | j + 1 => up j ++ en h (j + 1)

theorem len_en (j : Nat) : (en h j).length ≤ 2 := by
  unfold en
  cases Nat.beq j h with
  | true => exact Nat.le_succ 1
  | false => exact Nat.le_refl 2

theorem mem_en (j : Nat) : ∀ a, a ∈ en h j → a = j := by
  unfold en
  cases Nat.beq j h with
  | true =>
    intro a m
    cases m with
    | head => rfl
    | tail _ m => exact nomatch m
  | false =>
    intro a m
    cases m with
    | head => rfl
    | tail _ m =>
      cases m with
      | head => rfl
      | tail _ m => exact nomatch m

theorem len_up : ∀ j, (up h j).length ≤ 2 * j + 1
  | 0 => Nat.le_refl 1
  | j + 1 => by
    show (up h j ++ en h (j + 1)).length ≤ _
    rw [ln]
    exact Nat.le_trans (Nat.add_le_add (len_up j) (len_en h (j + 1))) (Nat.le_of_eq (by lib_nat))

variable {B : Type} (F : Nat → Nat → Nat → B)

/-- the triples with largest index j + 1 -/
def sh (j : Nat) : List B := tri F (en h (j + 1)) (up h (j + 1)) (up h (j + 1)) ++ (tri F (up h j) (en h (j + 1)) (up h (j + 1)) ++ tri F (up h j) (up h j) (en h (j + 1)))

theorem len_sh (j : Nat) : (sh h F j).length ≤ 26 * ((j + 1) * (j + 1)) := by
  unfold sh
  rw [ln, ln, len_tri, len_tri, len_tri]
  have e := len_en h (j + 1)
  have u := len_up h j
  have w := len_up h (j + 1)
  refine Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul e (Nat.mul_le_mul w w)) (Nat.add_le_add (Nat.mul_le_mul u (Nat.mul_le_mul e w)) (Nat.mul_le_mul u (Nat.mul_le_mul u e)))) ?_
  have q : 26 * ((j + 1) * (j + 1)) = 2 * ((2 * (j + 1) + 1) * (2 * (j + 1) + 1)) + ((2 * j + 1) * (2 * (2 * (j + 1) + 1)) + (2 * j + 1) * ((2 * j + 1) * 2)) + (2 * (j * j) + 4 * j) := by lib_nat
  rw [q]
  exact Nat.le_add_right _ _

/-- **all modes as shells** -/
theorem cube_eq (g : B → R) : ∀ J, pr K g (tri F (up h J) (up h J) (up h J)) = K.mul (g (F 0 0 0)) (pr K g (flat (sh h F) J))
  | 0 => rfl
  | J + 1 => by
    show pr K g (tri F (up h J ++ en h (J + 1)) (up h (J + 1)) (up h (J + 1))) = K.mul (g (F 0 0 0)) (pr K g (sh h F J ++ flat (sh h F) J))
    rw [t1]
    have a : pr K g (tri F (up h J) (up h (J + 1)) (up h (J + 1))) = K.mul (pr K g (tri F (up h J) (up h J) (up h (J + 1)))) (pr K g (tri F (up h J) (en h (J + 1)) (up h (J + 1)))) :=
      t2 K F g (up h J) (up h J) (en h (J + 1)) (up h (J + 1))
    have b : pr K g (tri F (up h J) (up h J) (up h (J + 1))) = K.mul (pr K g (tri F (up h J) (up h J) (up h J))) (pr K g (tri F (up h J) (up h J) (en h (J + 1)))) :=
      t3 K F g (up h J) (up h J) (up h J) (en h (J + 1))
    rw [a, b, cube_eq g J, pr_app]
    unfold sh
    rw [pr_app, pr_app]
    lib_ring

/-- the shells up to h, and nothing after -/
def shc (j : Nat) : List B := match Nat.decLt j h with
  | isTrue _ => sh h F j
  | isFalse _ => []

theorem shc_flat : ∀ J, J ≤ h → flat (shc h F) J = flat (sh h F) J
  | 0, _ => rfl
  | J + 1, hJ => by
    have e : shc h F J = sh h F J := by
      unfold shc
      cases Nat.decLt J h with
      | isTrue _ => rfl
      | isFalse n => exact absurd hJ n
    show shc h F J ++ flat (shc h F) J = sh h F J ++ flat (sh h F) J
    rw [e, shc_flat J (Nat.le_of_succ_le hJ)]

end

theorem exi (k h : Nat) (H : k ≤ h) : ∃ i, k + i = h := by
  induction H with
  | refl => exact ⟨0, rfl⟩
  | step _ ih =>
    obtain ⟨i, hi⟩ := ih
    exact ⟨i + 1, congrArg Nat.succ hi⟩

/-! ## the loss -/

section
variable (O : ORing K) (p : R) (s : Nat → R) (s0 : s 0 = K.zero) (hs : ∀ k, s (k + 2) = K.add (K.mul p (s (k + 1))) (K.neg (s k)))
variable (hp : O.le p (tw K)) (h : Nat) (sn : ∀ k, k ≤ h → O.le K.zero (s k))

/-- the mass of a mode -/
def ms (a b c : Nat) : R := K.add (K.mul (s a) (s a)) (K.add (K.mul (s b) (s b)) (K.mul (s c) (s c)))

theorem ms_nn (a b c : Nat) : O.le K.zero (ms K s a b c) := nn_add K O _ _ (TwistGap.sq0 K O _) (nn_add K O _ _ (TwistGap.sq0 K O _) (TwistGap.sq0 K O _))

include s0 hs hp sn in
theorem ms_low (h1 : O.le K.zero K.one) (top : s h = tw K) (j : Nat) (hj : j < h) (a b c : Nat) (e : a = j + 1 ∨ b = j + 1 ∨ c = j + 1) :
    O.le (K.mul (fo K) (K.mul (cN K (j + 1)) (cN K (j + 1)))) (K.mul (K.mul (cN K h) (cN K h)) (ms K s a b c)) := by
  obtain ⟨i, hi⟩ := exi (j + 1) h hj
  have l := to_sub K O _ _ (mass_low K p s s0 hs O hp h sn h1 top (j + 1) i hi)
  have N := SU2CharExp.cN_nn K O h1 h
  have q : ∀ x y, O.le K.zero (K.mul (K.mul (cN K h) (cN K h)) (K.add (K.mul (s x) (s x)) (K.mul (s y) (s y)))) :=
    fun x y => O.mul_nonneg _ _ (O.mul_nonneg _ _ N N) (nn_add K O _ _ (TwistGap.sq0 K O _) (TwistGap.sq0 K O _))
  unfold ms
  cases e with
  | inl e =>
    rw [e]
    refine of_cert K O _ _ _ (nn_add K O _ _ l (q b c)) ?_
    generalize K.mul (fo K) (K.mul (cN K (j + 1)) (cN K (j + 1))) = z
    lib_ring
  | inr e =>
    cases e with
    | inl e =>
      rw [e]
      refine of_cert K O _ _ _ (nn_add K O _ _ l (q a c)) ?_
      generalize K.mul (fo K) (K.mul (cN K (j + 1)) (cN K (j + 1))) = z
      lib_ring
    | inr e =>
      rw [e]
      refine of_cert K O _ _ _ (nn_add K O _ _ l (q a b)) ?_
      generalize K.mul (fo K) (K.mul (cN K (j + 1)) (cN K (j + 1))) = z
      lib_ring

/-- a mass which is large enough for the shell j + 1 -/
def Lg (j : Nat) (m : R) : Prop := O.le K.zero m ∧ O.le (K.mul (fo K) (K.mul (cN K (j + 1)) (cN K (j + 1)))) (K.mul (K.mul (cN K h) (cN K h)) m)

theorem shc_len (j : Nat) : (shc h (ms K s) j).length ≤ 26 * ((j + 1) * (j + 1)) := by
  unfold shc
  cases Nat.decLt j h with
  | isTrue _ => exact len_sh h (ms K s) j
  | isFalse _ => exact Nat.zero_le _

include s0 hs hp sn in
theorem sh_lg (h1 : O.le K.zero K.one) (top : s h = tw K) (j : Nat) (hj : j < h) (m : R) (hm : m ∈ sh h (ms K s) j) : Lg K O h j m := by
  have P : ∀ a b c, (a = j + 1 ∨ b = j + 1 ∨ c = j + 1) → Lg K O h j (ms K s a b c) :=
    fun a b c e => ⟨ms_nn K O s a b c, ms_low K O p s s0 hs hp h sn h1 top j hj a b c e⟩
  have A := mem_tri (ms K s) (Lg K O h j) (en h (j + 1)) (up h (j + 1)) (up h (j + 1)) (fun a ha b _ c _ => P a b c (Or.inl (mem_en h (j + 1) a ha)))
  have B := mem_tri (ms K s) (Lg K O h j) (up h j) (en h (j + 1)) (up h (j + 1)) (fun a _ b hb c _ => P a b c (Or.inr (Or.inl (mem_en h (j + 1) b hb))))
  have C := mem_tri (ms K s) (Lg K O h j) (up h j) (up h j) (en h (j + 1)) (fun a _ b _ c hc => P a b c (Or.inr (Or.inr (mem_en h (j + 1) c hc))))
  exact Or.elim (TorusComb.mem_ap m _ _ hm) (A m) (fun x => Or.elim (TorusComb.mem_ap m _ _ x) (B m) (C m))

include s0 hs hp sn in
theorem shc_lg (h1 : O.le K.zero K.one) (top : s h = tw K) (j : Nat) (m : R) (hm : m ∈ shc h (ms K s) j) : Lg K O h j m := by
  unfold shc at hm
  revert hm
  cases Nat.decLt j h with
  | isTrue hj => exact fun hm => sh_lg K O p s s0 hs hp h sn h1 top j hj m hm
  | isFalse _ => exact fun hm => nomatch hm

include s0 hs hp sn in
/-- **the Gaussian loss of the nonzero modes of the box** -/
theorem loss (h1 : O.le K.zero K.one) (top : s h = tw K) (r : Nat → R) (hr : ∀ j, K.mul (cN K (j + 1)) (r j) = K.one) (r0 : ∀ j, O.le K.zero (r j)) (q : R)
    (hq : K.mul (K.mul (fo K) (K.mul (fo K) (fo K))) q = K.one) (q0 : O.le K.zero q) (T : Nat) (hT : h + h ≤ T) :
    O.le (K.mul (cN K 3) (pr K (fun m => dt K m (T + T + (T + T))) (flat (sh h (ms K s)) h)))
      (K.mul (cN K 16) (K.mul (pr K (fun m => dt K m (T + T)) (flat (sh h (ms K s)) h)) (pr K (fun m => dt K m (T + T)) (flat (sh h (ms K s)) h)))) := by
  have b := box K O h1 r hr r0 q hq q0 h T hT (shc h (ms K s)) (shc_len K s h) (shc_lg K O p s s0 hs hp h sn h1 top) h
  rw [shc_flat h (ms K s) h (Nat.le_refl h)] at b
  exact b

end

end BoxModes

#print axioms BoxModes.len_sh
#print axioms BoxModes.cube_eq
#print axioms BoxModes.ms_low
#print axioms BoxModes.loss
