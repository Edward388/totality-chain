/-
  ym/GridIt — T45, CL1-b3 (Band0, region of BandP, step 47m-15dx): **the grid sum of a product over the links**.
  The averages of ym/WtAve need the grid sum of the function of a cell.  This function is a product over the links, and every link has its own three coordinates, in some order.
    jj       the grid sum over n variables is an iterated sum over the list of the coordinates
    perm     **the order of the coordinates does not matter**
    prod     **if every factor sees only its own block of coordinates, the sum of the product is the product of the sums of the blocks**
    lo, hi   so bounds for the sum of one block give bounds for the grid
  The coordinates of the box are not put in here; BandP, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.GridCfg

namespace GridIt

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open BlockSum (sN)
open PivGau (Vn JJ)
open PivGrid (J1)
open LinkIntegral (pwR)

def pk (d : Decidable p) (u v : Nat) : Nat := match d with
  | isTrue _ => u
  | isFalse _ => v

/-- the value v at the place a -/
def upd (x : Nat → Nat) (a v : Nat) (i : Nat) : Nat := pk (Nat.decEq i a) v (x i)

theorem upd_e (x : Nat → Nat) (a v : Nat) : upd x a v a = v := by
  unfold upd
  cases Nat.decEq a a with
  | isTrue _ => rfl
  | isFalse h => exact absurd rfl h
theorem upd_n (x : Nat → Nat) (a v i : Nat) (h : i ≠ a) : upd x a v i = x i := by
  unfold upd
  cases Nat.decEq i a with
  | isTrue e => exact absurd e h
  | isFalse _ => rfl
theorem upd_x (x y : Nat → Nat) (h : ∀ i, x i = y i) (a v i : Nat) : upd x a v i = upd y a v i := by
  unfold upd
  rw [h i]
theorem upd_c (x : Nat → Nat) (a b v u : Nat) (h : a ≠ b) (i : Nat) : upd (upd x a v) b u i = upd (upd x b u) a v i := by
  cases Nat.decEq i b with
  | isTrue e =>
    subst e
    rw [upd_e, upd_n _ a v i (fun q => h q.symm), upd_e]
  | isFalse n =>
    rw [upd_n _ b u i n]
    cases Nat.decEq i a with
    | isTrue e =>
      subst e
      rw [upd_e, upd_e]
    | isFalse m => rw [upd_n _ a v i m, upd_n _ a v i m, upd_n _ b u i n]

theorem sN_cg (f g : Nat → Q) (h : ∀ v, f v = g v) : ∀ n, sN ratR f n = sN ratR g n
  | 0 => rfl
  | n + 1 => by
    show ratR.add (sN ratR f n) (f n) = ratR.add (sN ratR g n) (g n)
    rw [sN_cg f g h n, h n]
theorem sN_ad (f g : Nat → Q) : ∀ n, sN ratR (fun v => ratR.add (f v) (g v)) n = ratR.add (sN ratR f n) (sN ratR g n)
  | 0 => by
    show ratR.zero = ratR.add ratR.zero ratR.zero
    lib_ring
  | n + 1 => by
    show ratR.add (sN ratR (fun v => ratR.add (f v) (g v)) n) (ratR.add (f n) (g n)) = ratR.add (ratR.add (sN ratR f n) (f n)) (ratR.add (sN ratR g n) (g n))
    rw [sN_ad f g n]
    generalize sN ratR f n = a
    generalize sN ratR g n = b
    lib_ring
theorem sN_z : ∀ n, sN ratR (fun _ => ratR.zero) n = ratR.zero
  | 0 => rfl
  | n + 1 => by
    show ratR.add (sN ratR (fun _ => ratR.zero) n) ratR.zero = ratR.zero
    rw [sN_z n]
    lib_ring
theorem sN_sw (F : Nat → Nat → Q) (m : Nat) : ∀ n, sN ratR (fun u => sN ratR (fun v => F u v) m) n = sN ratR (fun v => sN ratR (fun u => F u v) n) m
  | 0 => (sN_z m).symm
  | n + 1 => by
    show ratR.add (sN ratR (fun u => sN ratR (fun v => F u v) m) n) (sN ratR (fun v => F n v) m) = sN ratR (fun v => ratR.add (sN ratR (fun u => F u v) n) (F n v)) m
    rw [sN_sw F m n, sN_ad]

/-- a function of the values -/
def Ex (Φ : (Nat → Nat) → Q) : Prop := ∀ x y, (∀ i, x i = y i) → Φ x = Φ y
/-- the coordinate a is not seen -/
def Ig (Φ : (Nat → Nat) → Q) (a : Nat) : Prop := ∀ x v, Φ (upd x a v) = Φ x

section
variable (G : Nat)

/-- **the iterated sum over a list of coordinates** -/
def It : List Nat → ((Nat → Nat) → Q) → (Nat → Nat) → Q
  | [], Φ, x => Φ x
  | a :: l, Φ, x => sN ratR (fun v => It l Φ (upd x a v)) G

theorem it_cg (Φ Ψ : (Nat → Nat) → Q) (h : ∀ x, Φ x = Ψ x) : ∀ (l : List Nat) (x : Nat → Nat), It G l Φ x = It G l Ψ x
  | [], x => h x
  | a :: l, x => sN_cg _ _ (fun v => it_cg Φ Ψ h l (upd x a v)) G
theorem it_ex (Φ : (Nat → Nat) → Q) (h : Ex Φ) : ∀ l : List Nat, Ex (It G l Φ)
  | [] => h
  | a :: l => fun x y k => sN_cg _ _ (fun v => it_ex Φ h l _ _ (upd_x x y k a v)) G
theorem it_ap (Φ : (Nat → Nat) → Q) (L : List Nat) : ∀ (l : List Nat) (x : Nat → Nat), It G (l ++ L) Φ x = It G l (It G L Φ) x
  | [], _ => rfl
  | a :: l, x => sN_cg _ _ (fun v => it_ap Φ L l (upd x a v)) G
theorem it_ig (Φ : (Nat → Nat) → Q) (h : Ex Φ) (a : Nat) (ha : Ig Φ a) : ∀ l : List Nat, (∀ b, b ∈ l → b ≠ a) → Ig (It G l Φ) a
  | [], _ => ha
  | b :: l, k => fun x v => sN_cg _ _ (fun u =>
      (it_ex G Φ h l _ _ (upd_c x a b v u (fun e => k b (List.Mem.head _) e.symm))).trans (it_ig Φ h a ha l (fun c hc => k c (List.Mem.tail _ hc)) (upd x b u) v)) G
theorem it_ml (F R : (Nat → Nat) → Q) : ∀ (l : List Nat), (∀ a, a ∈ l → Ig F a) → ∀ x, It G l (fun x => ratR.mul (F x) (R x)) x = ratR.mul (F x) (It G l R x)
  | [], _, _ => rfl
  | a :: l, h, x => by
    refine Eq.trans (sN_cg _ (fun v => ratR.mul (F x) (It G l R (upd x a v))) (fun v => ?_) G) (GridCmp.sN_c ratR (F x) (fun v => It G l R (upd x a v)) G)
    rw [it_ml F R l (fun b hb => h b (List.Mem.tail _ hb)) (upd x a v), h a (List.Mem.head _) x v]

/-- **the order of the coordinates** -/
theorem perm (Φ : (Nat → Nat) → Q) (h : Ex Φ) {l L : List Nat} (p : List.Perm l L) : ∀ x, It G l Φ x = It G L Φ x := by
  induction p with
  | nil => exact fun _ => rfl
  | cons a _ ih => exact fun x => sN_cg _ _ (fun v => ih (upd x a v)) G
  | swap a b l =>
    intro x
    cases Nat.decEq a b with
    | isTrue e =>
      subst e
      rfl
    | isFalse n =>
      show sN ratR (fun u => sN ratR (fun v => It G l Φ (upd (upd x b u) a v)) G) G = sN ratR (fun v => sN ratR (fun u => It G l Φ (upd (upd x a v) b u)) G) G
      rw [sN_sw]
      exact sN_cg _ _ (fun v => sN_cg _ _ (fun u => it_ex G Φ h l _ _ (upd_c x b a u v (fun e => n e.symm))) G) G
  | trans _ _ i1 i2 => exact fun x => (i1 x).trans (i2 x)

/-! ## the grid sum -/

def up : Nat → List Nat
  | 0 => []
  | n + 1 => up n ++ [n]

/-- the values of a point of the grid -/
def fn (x : Nat → Nat) : (n : Nat) → Vn Nat n → Nat → Nat
  | 0, _ => x
  | n + 1, z => upd (fn x n z.2) n z.1

/-- **the grid sum is an iterated sum** -/
theorem jj (x : Nat → Nat) : ∀ (n : Nat) (Φ : (Nat → Nat) → Q), JJ (J1 G) n (fun z => Φ (fn x n z)) = It G (up n) Φ x
  | 0, _ => rfl
  | n + 1, Φ => (jj x n (It G [n] Φ)).trans (it_ap G Φ [n] (up n) x).symm

/-! ## products -/

def fl : List (List Nat × ((Nat → Nat) → Q)) → List Nat
  | [] => []
  | b :: B => b.1 ++ fl B
def pf : List (List Nat × ((Nat → Nat) → Q)) → (Nat → Nat) → Q
  | [], _ => ratR.one
  | b :: B, x => ratR.mul (b.2 x) (pf B x)
def pI (x : Nat → Nat) : List (List Nat × ((Nat → Nat) → Q)) → Q
  | [] => ratR.one
  | b :: B => ratR.mul (It G b.1 b.2 x) (pI x B)

/-- every factor sees its own block only -/
def Ok : List (List Nat × ((Nat → Nat) → Q)) → Prop
  | [] => True
  | b :: B => Ex b.2 ∧ (∀ a, a ∈ fl B → Ig b.2 a) ∧ (∀ a, a ∈ b.1 → Ig (pf B) a ∧ ∀ c, c ∈ fl B → c ≠ a) ∧ Ok B

theorem pf_ex : ∀ B, Ok B → Ex (pf B)
  | [], _ => fun _ _ _ => rfl
  | b :: B, h => fun x y k => by
    show ratR.mul (b.2 x) (pf B x) = ratR.mul (b.2 y) (pf B y)
    rw [h.1 x y k, pf_ex B h.2.2.2 x y k]

/-- **the sum of the product** -/
theorem prod (x : Nat → Nat) : ∀ B, Ok B → It G (fl B) (pf B) x = pI G x B
  | [], _ => rfl
  | b :: B, h => by
    obtain ⟨_, h2, h3, h4⟩ := h
    have e := pf_ex B h4
    refine Eq.trans (it_ap G (pf (b :: B)) (fl B) b.1 x) ?_
    refine Eq.trans (it_cg G _ (fun y => ratR.mul (It G (fl B) (pf B) y) (b.2 y)) (fun y => ?_) b.1 x) ?_
    · exact (it_ml G b.2 (pf B) (fl B) h2 y).trans (ratR.mul_comm _ _)
    · rw [it_ml G (It G (fl B) (pf B)) b.2 b.1 (fun a ha => it_ig G (pf B) e a (h3 a ha).1 (fl B) (h3 a ha).2) x, prod x B h4]
      exact ratR.mul_comm _ _

theorem mm (a b c d : Q) (a0 : ratO.le ratR.zero a) (d0 : ratO.le ratR.zero d) (h : ratO.le a b) (k : ratO.le c d) : ratO.le (ratR.mul a c) (ratR.mul b d) :=
  of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ h) d0) (ratO.mul_nonneg _ _ a0 (to_sub ratR ratO _ _ k))) (by lib_ring)

/-- powers written from the left -/
def pl (c : Q) : Nat → Q
  | 0 => ratR.one
  | n + 1 => ratR.mul c (pl c n)
theorem pl_nn (c : Q) (c0 : ratO.le ratR.zero c) : ∀ n, ratO.le ratR.zero (pl c n)
  | 0 => RootLow.o1
  | n + 1 => ratO.mul_nonneg _ _ c0 (pl_nn c c0 n)
theorem pI_nn (x : Nat → Nat) : ∀ B, (∀ b, b ∈ B → ratO.le ratR.zero (It G b.1 b.2 x)) → ratO.le ratR.zero (pI G x B)
  | [], _ => RootLow.o1
  | b :: B, h => ratO.mul_nonneg _ _ (h b (List.Mem.head _)) (pI_nn x B (fun c hc => h c (List.Mem.tail _ hc)))

/-- **from below** -/
theorem lo (x : Nat → Nat) (c : Q) (c0 : ratO.le ratR.zero c) : ∀ B, (∀ b, b ∈ B → ratO.le c (It G b.1 b.2 x)) → ratO.le (pl c B.length) (pI G x B)
  | [], _ => ratO.le_refl _
  | b :: B, h => mm _ _ _ _ c0 (pI_nn G x B (fun d hd => ratO.le_trans _ _ _ c0 (h d (List.Mem.tail _ hd)))) (h b (List.Mem.head _)) (lo x c c0 B (fun d hd => h d (List.Mem.tail _ hd)))
/-- **from above** -/
theorem hi (x : Nat → Nat) (c : Q) (c0 : ratO.le ratR.zero c) : ∀ B, (∀ b, b ∈ B → ratO.le ratR.zero (It G b.1 b.2 x) ∧ ratO.le (It G b.1 b.2 x) c) → ratO.le (pI G x B) (pl c B.length)
  | [], _ => ratO.le_refl _
  | b :: B, h => mm _ _ _ _ (h b (List.Mem.head _)).1 (pl_nn c c0 B.length) (h b (List.Mem.head _)).2 (hi x c c0 B (fun d hd => h d (List.Mem.tail _ hd)))
end

end GridIt
#print axioms GridIt.upd_e
#print axioms GridIt.upd_n
#print axioms GridIt.upd_x
#print axioms GridIt.upd_c
#print axioms GridIt.sN_cg
#print axioms GridIt.sN_ad
#print axioms GridIt.sN_z
#print axioms GridIt.sN_sw
#print axioms GridIt.it_cg
#print axioms GridIt.it_ex
#print axioms GridIt.it_ap
#print axioms GridIt.it_ig
#print axioms GridIt.it_ml
#print axioms GridIt.perm
#print axioms GridIt.jj
#print axioms GridIt.pf_ex
#print axioms GridIt.prod
#print axioms GridIt.mm
#print axioms GridIt.pl_nn
#print axioms GridIt.pI_nn
#print axioms GridIt.lo
#print axioms GridIt.hi
