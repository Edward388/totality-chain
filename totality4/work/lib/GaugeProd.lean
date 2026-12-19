/-
  lib/GaugeProd.lean — T46 shared library: direct products in finite gauge theory.  Handles, crosscaps and punctures
  factor for every product function; no characters are used (lib/GaugeGenus, lib/GaugeCross, lib/GaugePunct).
    prG          the direct product of two groups;  prl  the list of pairs;  ten f h (x, y) = f x h y
    sum_prl      Σ over pairs of u(a) v(b) = (Σ u)(Σ v)
    S_ten, Cr_ten, Pu_ten    the factorisation of the three sums
    dlt_ten      the delta function of the product is the product of the delta functions
    surf_mul     number of solutions of Π [a_i, b_i] = 1 in G x H = (number in G)(number in H), and the same
    cross_mul    for a_1² ... a_k² = 1
    s3q8_torus   720 = 18 · 40 commuting pairs in S_3 x Q_8
  Any commutative semiring. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.GaugeTorus
import lib.Jacobsthal

namespace LibGaugeProd
open LibSum LibSemi LibGS LibLegSum LibRepOps LibGroupConv LibGaugeGenus LibGaugeCross LibGaugePunct LibGaugeInt

/-- Direct product. -/
def prG {G H : Type} (A : Grp G) (B : Grp H) : Grp (G × H) where
  mul := fun x y => (A.mul x.1 y.1, B.mul x.2 y.2)
  inv := fun x => (A.inv x.1, B.inv x.2)
  one := (A.one, B.one)
  assoc := fun x y z => by
    show (A.mul (A.mul x.1 y.1) z.1, B.mul (B.mul x.2 y.2) z.2) = (A.mul x.1 (A.mul y.1 z.1), B.mul x.2 (B.mul y.2 z.2))
    rw [A.assoc, B.assoc]
  one_mul := fun x => by show (A.mul A.one x.1, B.mul B.one x.2) = x; rw [A.one_mul, B.one_mul]
  mul_one := fun x => by show (A.mul x.1 A.one, B.mul x.2 B.one) = x; rw [A.mul_one, B.mul_one]
  inv_mul := fun x => by show (A.mul (A.inv x.1) x.1, B.mul (B.inv x.2) x.2) = _; rw [A.inv_mul, B.inv_mul]
  mul_inv := fun x => by show (A.mul x.1 (A.inv x.1), B.mul x.2 (B.inv x.2)) = _; rw [A.mul_inv, B.mul_inv]

/-- All pairs. -/
def prl {G H : Type} : List G → List H → List (G × H)
  | [], _ => []
  | a :: l, m => m.map (fun b => (a, b)) ++ prl l m

variable {R : Type} (K : CSemi R) {G H : Type} (A : Grp G) (B : Grp H) (l : List G) (m : List H)

/-- Product function. -/
def ten (f : G → R) (h : H → R) (x : G × H) : R := K.mul (f x.1) (h x.2)

theorem sum_prl (u : G → R) (v : H → R) : ∀ l : List G, sum K (ten K u v) (prl l m) = K.mul (sum K u l) (sum K v m)
  | [] => (K.zero_mul _).symm
  | a :: l => by
    show sum K (ten K u v) (m.map (fun b => (a, b)) ++ prl l m) = K.mul (K.add (u a) (sum K u l)) (sum K v m)
    rw [sum_append, sum_prl u v l, sum_map, K.mul_comm (K.add _ _), K.distrib, K.mul_comm _ (u a), K.mul_comm _ (sum K u l), mul_sum K (u a)]
    rfl

/-- **Handles factor.** -/
theorem S_ten (f : G → R) (h : H → R) : ∀ g x,
    S K (prG A B) (prl l m) (ten K f h) g x = ten K (S K A l f g) (S K B m h g) x
  | 0, _ => rfl
  | g + 1, x => by
    show sum K (fun a => sum K (fun b => S K (prG A B) (prl l m) (ten K f h) g _) (prl l m)) (prl l m) = _
    have inner : ∀ a : G × H, sum K (fun b => S K (prG A B) (prl l m) (ten K f h) g
        ((prG A B).mul ((prG A B).mul ((prG A B).mul a b) ((prG A B).inv a)) ((prG A B).mul ((prG A B).inv b) x))) (prl l m)
        = K.mul (sum K (fun b => S K A l f g (A.mul (A.mul (A.mul a.1 b) (A.inv a.1)) (A.mul (A.inv b) x.1))) l)
            (sum K (fun b => S K B m h g (B.mul (B.mul (B.mul a.2 b) (B.inv a.2)) (B.mul (B.inv b) x.2))) m) := fun a => by
      rw [sum_ext K _ _ (fun b => S_ten f h g _) (prl l m)]
      exact sum_prl K m
        (fun b => S K A l f g (A.mul (A.mul (A.mul a.1 b) (A.inv a.1)) (A.mul (A.inv b) x.1)))
        (fun b => S K B m h g (B.mul (B.mul (B.mul a.2 b) (B.inv a.2)) (B.mul (B.inv b) x.2))) l
    rw [sum_ext K _ _ inner (prl l m)]
    exact sum_prl K m
      (fun a => sum K (fun b => S K A l f g (A.mul (A.mul (A.mul a b) (A.inv a)) (A.mul (A.inv b) x.1))) l)
      (fun a => sum K (fun b => S K B m h g (B.mul (B.mul (B.mul a b) (B.inv a)) (B.mul (B.inv b) x.2))) m) l

/-- **Crosscaps factor.** -/
theorem Cr_ten (f : G → R) (h : H → R) : ∀ k x,
    Cr K (prG A B) (prl l m) (ten K f h) k x = ten K (Cr K A l f k) (Cr K B m h k) x
  | 0, _ => rfl
  | k + 1, x => by
    show sum K (fun a => Cr K (prG A B) (prl l m) (ten K f h) k _) (prl l m) = _
    rw [sum_ext K _ _ (fun a => Cr_ten f h k _) (prl l m)]
    exact sum_prl K m (fun a => Cr K A l f k (A.mul (A.mul a a) x.1)) (fun a => Cr K B m h k (B.mul (B.mul a a) x.2)) l

/-- **Punctures factor.** -/
theorem Pu_ten (f : G → R) (h : H → R) : ∀ ts x,
    Pu K (prG A B) (prl l m) (ten K f h) ts x = ten K (Pu K A l f (ts.map Prod.fst)) (Pu K B m h (ts.map Prod.snd)) x
  | [], _ => rfl
  | t :: ts, x => by
    show sum K (fun b => Pu K (prG A B) (prl l m) (ten K f h) ts _) (prl l m) = _
    rw [sum_ext K _ _ (fun b => Pu_ten f h ts _) (prl l m)]
    exact sum_prl K m (fun b => Pu K A l f (ts.map Prod.fst) (A.mul (cj A b t.1) x.1))
      (fun b => Pu K B m h (ts.map Prod.snd) (B.mul (cj B b t.2) x.2)) l

variable [DecidableEq G] [DecidableEq H]

theorem dlt_ten (x : G × H) : dlt K (prG A B) x = ten K (dlt K A) (dlt K B) x := by
  obtain ⟨a, b⟩ := x
  unfold dlt ten
  rw [← LibJac.indK_and]
  refine congrArg (indK K) ?_
  by_cases h1 : a = A.one
  · by_cases h2 : b = B.one
    · rw [decide_eq_true (show (a, b) = (prG A B).one by rw [h1, h2]; rfl), decide_eq_true h1, decide_eq_true h2]; rfl
    · rw [decide_eq_false (fun h => h2 (congrArg Prod.snd h)), decide_eq_false h2]; cases decide (a = A.one) <;> rfl
  · rw [decide_eq_false (fun h => h1 (congrArg Prod.fst h)), decide_eq_false h1]; rfl

/-- **Orientable surfaces: the count is multiplicative.** -/
theorem surf_mul (g : Nat) : S K (prG A B) (prl l m) (dlt K (prG A B)) g (prG A B).one
    = K.mul (S K A l (dlt K A) g A.one) (S K B m (dlt K B) g B.one) :=
  (S_congr K _ _ _ _ (dlt_ten K A B) g _).trans (S_ten K A B l m _ _ g _)

/-- **Non-orientable surfaces: the count is multiplicative.** -/
theorem cross_mul (k : Nat) : Cr K (prG A B) (prl l m) (dlt K (prG A B)) k (prG A B).one
    = K.mul (Cr K A l (dlt K A) k A.one) (Cr K B m (dlt K B) k B.one) :=
  (Cr_congr K _ _ _ _ (dlt_ten K A B) k _).trans (Cr_ten K A B l m _ _ k _)

/-- **Commuting pairs in a group of order 48.** -/
theorem s3q8_torus : S Zs (prG S3 Q8) (prl eS3 eQ8) (dlt Zs (prG S3 Q8)) 1 (prG S3 Q8).one = 720 := by
  rw [surf_mul, LibGaugeTorus.s3_torus, LibGaugeTorus.q8_torus]; rfl

end LibGaugeProd

#print axioms LibGaugeProd.sum_prl
#print axioms LibGaugeProd.S_ten
#print axioms LibGaugeProd.Cr_ten
#print axioms LibGaugeProd.Pu_ten
#print axioms LibGaugeProd.dlt_ten
#print axioms LibGaugeProd.surf_mul
#print axioms LibGaugeProd.cross_mul
#print axioms LibGaugeProd.s3q8_torus
