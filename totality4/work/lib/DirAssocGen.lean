/-
  lib/DirAssocGen.lean — T46 shared library, cycle 838 (G838b): general associativity of Dirichlet convolution (no multiplicativity hypothesis).

    D2_le        0 < d ≤ n ⇒ (f ⋆ g)(d) = Σ_{a,b ≤ n} [ab = d] f(a)g(b)
    coll_gen     Σ_{d ≤ n} [P d = n][t = d] X = [P t = n] X   (1 ≤ t, t > n ⇒ P t ≠ n)
    triple_l     ((f ⋆ g) ⋆ h)(n) = Σ_{a,b,c ≤ n} [(ab)c = n] f(a)g(b)h(c)
    triple_r     (f ⋆ (g ⋆ h))(n) = Σ_{a,b,c ≤ n} [a(bc) = n] f(a)(g(b)h(c))
    dconv_assoc_gen   (f ⋆ g) ⋆ h = f ⋆ (g ⋆ h)   (any f, g, h, n > 0)
  Lean 4 core only, no axioms.
-/
import lib.DirRange

namespace LibDirAssocGen
open DetChain LibRing LibSum LibDirConv LibDirRange

variable {R : Type} (K : CRing R)

local notation "Σ[" l "] " F => sum (toSemi K) F l

theorem ind_zero (b : Bool) : ind K b K.zero = K.zero := by cases b <;> rfl

theorem ind_sum {A : Type} (b : Bool) (F : A → R) (l : List A) :
    ind K b (sum (toSemi K) F l) = sum (toSemi K) (fun x => ind K b (F x)) l := by
  cases b with
  | true => rfl
  | false => exact (sum_zero (toSemi K) l).symm

theorem ind_mul_l (b : Bool) (x y : R) : K.mul (ind K b x) y = ind K b (K.mul x y) := by
  cases b with
  | true => rfl
  | false => show K.mul K.zero y = K.zero; lib_ring

theorem ind_mul_r (b : Bool) (x y : R) : K.mul x (ind K b y) = ind K b (K.mul x y) := by
  cases b with
  | true => rfl
  | false => show K.mul x K.zero = K.zero; lib_ring

theorem D2_le (f g : Nat → R) {d n : Nat} (hd : 0 < d) (hdn : d ≤ n) :
    dconv K f g d = Σ[rg n] (fun a => Σ[rg n] (fun b => ind K (Nat.beq (a * b) d) (K.mul (f a) (g b)))) := by
  obtain ⟨j, hj⟩ := Nat.le.dest hdn
  rw [dconv_D2 K f g d hd j, hj]

/-- **Middle collapse.** -/
theorem coll_gen (P : Nat → Nat) (X : R) (t n : Nat) (ht : 1 ≤ t) (hP : n < t → P t ≠ n) :
    (Σ[rg n] (fun d => ind K (Nat.beq (P d) n) (ind K (Nat.beq t d) X))) = ind K (Nat.beq (P t) n) X := by
  have hpt : ∀ d, ind K (Nat.beq (P d) n) (ind K (Nat.beq t d) X) = ind K (Nat.beq d t) (ind K (Nat.beq (P t) n) X) := fun d => by
    cases hb : Nat.beq t d with
    | true =>
      have e := Nat.eq_of_beq_eq_true hb
      rw [← e, LibDirRange.beq_true_of_eq (rfl : t = t)]
      cases Nat.beq (P t) n <;> rfl
    | false =>
      rw [LibDirRange.beq_false_of_ne (fun e => Nat.ne_of_beq_eq_false hb e.symm)]
      show ind K _ K.zero = K.zero; exact ind_zero K _
  rw [sum_ext (toSemi K) _ _ hpt]
  cases Nat.lt_or_ge n t with
  | inl hl =>
    rw [coll_zero K (fun _ => ind K (Nat.beq (P t) n) X) t n hl, LibDirRange.beq_false_of_ne (hP hl)]; rfl
  | inr hg => exact coll_one K (fun _ => ind K (Nat.beq (P t) n) X) t ht n hg

theorem one_le_mul {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) : 1 ≤ a * b := Nat.mul_pos ha hb

/-- **Left association as a triple sum.** -/
theorem triple_l (f g h : Nat → R) (n : Nat) (hn : 0 < n) :
    dconv K (dconv K f g) h n = Σ[rg n] (fun a => Σ[rg n] (fun b => Σ[rg n] (fun c =>
      ind K (Nat.beq (a * b * c) n) (K.mul (K.mul (f a) (g b)) (h c))))) := by
  rw [dconv_D2n K _ h n hn]
  -- L1, L2: expand the inner (f ⋆ g)(d) and move ind inside
  have hL : ∀ d c, ind K (Nat.beq (d * c) n) (K.mul (dconv K f g d) (h c))
      = Σ[rg n] (fun a => Σ[rg n] (fun b => ind K (Nat.beq (d * c) n) (ind K (Nat.beq (a * b) d) (K.mul (K.mul (f a) (g b)) (h c))))) := by
    intro d c
    cases hb : Nat.beq (d * c) n with
    | false => exact (sum_zero (toSemi K) _).symm.trans (sum_ext (toSemi K) _ _ (fun a => (sum_zero (toSemi K) _).symm) _)
    | true =>
      have e := Nat.eq_of_beq_eq_true hb
      have hd : 0 < d := by
        cases d with
        | zero => rw [Nat.zero_mul] at e; rw [← e] at hn; exact absurd hn (Nat.lt_irrefl 0)
        | succ d' => exact Nat.zero_lt_succ d'
      have hdn : d ≤ n := by
        cases c with
        | zero => rw [show d * 0 = 0 from rfl] at e; rw [← e] at hn; exact absurd hn (Nat.lt_irrefl 0)
        | succ c' => rw [← e]; exact Nat.le_add_left d (d * c')
      show K.mul (dconv K f g d) (h c) = _
      rw [D2_le K f g hd hdn]
      refine (sum_mul (toSemi K) _ _ _).trans (sum_ext (toSemi K) _ _ (fun a => ?_) _)
      refine (sum_mul (toSemi K) _ _ _).trans (sum_ext (toSemi K) _ _ (fun b => ?_) _)
      exact ind_mul_l K _ _ _
  rw [sum_ext (toSemi K) _ _ (fun d => sum_ext (toSemi K) _ _ (fun c => hL d c) _)]
  -- L3: Σ_d Σ_c Σ_a Σ_b → Σ_a Σ_b Σ_c Σ_d
  rw [sum_swap (toSemi K)]
  rw [sum_ext (toSemi K) _ _ (fun c => (sum_swap (toSemi K) _ _ _).trans
        (sum_ext (toSemi K) _ _ (fun a => sum_swap (toSemi K) _ _ _) _)) _]
  rw [sum_swap (toSemi K)]
  rw [sum_ext (toSemi K) _ _ (fun a => sum_swap (toSemi K) _ _ _) _]
  -- L4: collapse d
  apply sum_ext_mem (toSemi K); intro a ha
  apply sum_ext_mem (toSemi K); intro b hb
  apply sum_ext_mem (toSemi K); intro c hc
  exact coll_gen K (fun d => d * c) _ (a * b) n (one_le_mul (mem_rg ha).1 (mem_rg hb).1)
    (fun hl => mul_ne hn hl c)

/-- **Right association as a triple sum.** -/
theorem triple_r (f g h : Nat → R) (n : Nat) (hn : 0 < n) :
    dconv K f (dconv K g h) n = Σ[rg n] (fun a => Σ[rg n] (fun b => Σ[rg n] (fun c =>
      ind K (Nat.beq (a * (b * c)) n) (K.mul (f a) (K.mul (g b) (h c)))))) := by
  rw [dconv_D2n K f _ n hn]
  have hR : ∀ a e, ind K (Nat.beq (a * e) n) (K.mul (f a) (dconv K g h e))
      = Σ[rg n] (fun b => Σ[rg n] (fun c => ind K (Nat.beq (a * e) n) (ind K (Nat.beq (b * c) e) (K.mul (f a) (K.mul (g b) (h c)))))) := by
    intro a e
    cases hb : Nat.beq (a * e) n with
    | false => exact (sum_zero (toSemi K) _).symm.trans (sum_ext (toSemi K) _ _ (fun b => (sum_zero (toSemi K) _).symm) _)
    | true =>
      have ee := Nat.eq_of_beq_eq_true hb
      have he : 0 < e := by
        cases e with
        | zero => rw [show a * 0 = 0 from rfl] at ee; rw [← ee] at hn; exact absurd hn (Nat.lt_irrefl 0)
        | succ e' => exact Nat.zero_lt_succ e'
      have hen : e ≤ n := by
        cases a with
        | zero => rw [Nat.zero_mul] at ee; rw [← ee] at hn; exact absurd hn (Nat.lt_irrefl 0)
        | succ a' => rw [← ee, Nat.succ_mul]; exact Nat.le_add_left e (a' * e)
      show K.mul (f a) (dconv K g h e) = _
      rw [D2_le K g h he hen]
      refine (mul_sum (toSemi K) _ _ _).trans (sum_ext (toSemi K) _ _ (fun b => ?_) _)
      refine (mul_sum (toSemi K) _ _ _).trans (sum_ext (toSemi K) _ _ (fun c => ?_) _)
      exact ind_mul_r K _ _ _
  rw [sum_ext (toSemi K) _ _ (fun a => sum_ext (toSemi K) _ _ (fun e => hR a e) _)]
  -- Σ_a Σ_e Σ_b Σ_c → Σ_a Σ_b Σ_c Σ_e
  rw [sum_ext (toSemi K) _ _ (fun a => (sum_swap (toSemi K) _ _ _).trans
        (sum_ext (toSemi K) _ _ (fun b => sum_swap (toSemi K) _ _ _) _)) _]
  apply sum_ext_mem (toSemi K); intro a ha
  apply sum_ext_mem (toSemi K); intro b hb
  apply sum_ext_mem (toSemi K); intro c hc
  exact coll_gen K (fun e => a * e) _ (b * c) n (one_le_mul (mem_rg hb).1 (mem_rg hc).1)
    (fun hl => mul_ne' hn hl a)

/-- **General associativity.** -/
theorem dconv_assoc_gen (f g h : Nat → R) (n : Nat) (hn : 0 < n) :
    dconv K (dconv K f g) h n = dconv K f (dconv K g h) n := by
  rw [triple_l K f g h n hn, triple_r K f g h n hn]
  apply sum_ext (toSemi K); intro a
  apply sum_ext (toSemi K); intro b
  apply sum_ext (toSemi K); intro c
  rw [show a * (b * c) = a * b * c from by lib_nat]
  exact congrArg (ind K (Nat.beq (a * b * c) n)) (by generalize f a = x; generalize g b = y; generalize h c = z; lib_ring)

end LibDirAssocGen

#print axioms LibDirAssocGen.coll_gen
#print axioms LibDirAssocGen.triple_l
#print axioms LibDirAssocGen.triple_r
#print axioms LibDirAssocGen.dconv_assoc_gen

#print axioms LibDirAssocGen.ind_zero
#print axioms LibDirAssocGen.ind_sum
#print axioms LibDirAssocGen.ind_mul_l
#print axioms LibDirAssocGen.ind_mul_r
#print axioms LibDirAssocGen.D2_le
#print axioms LibDirAssocGen.one_le_mul
