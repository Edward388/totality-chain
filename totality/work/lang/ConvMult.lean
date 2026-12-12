/-
  lang/ConvMult — T51 / G4 (b1) at all n, glue for σ = R * C: **the Dirichlet convolution of multiplicative functions is
  multiplicative**, over the explicit divisor-pair lists
    dp n = [0..n] × [0..n],   cv f g n = Σ_{(d, e) ∈ dp n} [d e = n] f(d) g(e),
    conv_mult   f, g multiplicative, m, n > 0 coprime ⇒ cv f g (m n) = cv f g m · cv f g n.
  The counting step: for each (d, e), the quadruples ((d₁, e₁), (d₂, e₂)) with d₁e₁ = m, d₂e₂ = n, d = d₁d₂, e = e₁e₂
  number [d e = m n] (lang/DivSplit exists_, unique).
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.DivSplit
import FiniteRecChain
import lib.IntRing
import lib.RingTac

namespace ConvMult

open FTAChain DetChain LibInt LibGcd YMChain FiniteRecChain DivSplit

local notation "Z" => LibInt.intR

section
variable {G : Type} [DecidableEq G]
theorem dpos {a b : G} (h : a = b) : delta Z a b = (Z).one := ite_pos' _ _ h
theorem dneg {a b : G} (h : ¬ a = b) : delta Z a b = (Z).zero := ite_neg' _ _ h
end

theorem zsum {A : Type} : ∀ l : List A, sumK Z (fun _ => (Z).zero) l = (Z).zero
  | [] => rfl
  | _ :: l => by
    show (Z).add (Z).zero (sumK Z (fun _ => (Z).zero) l) = (Z).zero
    rw [zsum l]; rfl

theorem delta_pair {A B : Type} [DecidableEq A] [DecidableEq B] (x y : A × B) :
    delta Z x y = (Z).mul (delta Z x.1 y.1) (delta Z x.2 y.2) := by
  by_cases h1 : x.1 = y.1
  · by_cases h2 : x.2 = y.2
    · rw [dpos (Prod.ext h1 h2), dpos h1, dpos h2]; lib_ring
    · rw [dneg (show ¬ x = y from fun e => h2 (congrArg Prod.snd e)), dpos h1, dneg h2]; lib_ring
  · rw [dneg (show ¬ x = y from fun e => h1 (congrArg Prod.fst e)), dneg h1]; lib_ring

def nl : Nat → List Nat
  | 0 => [0]
  | k + 1 => nl k ++ [k + 1]

theorem zero_nl (a : Nat) : ∀ n, n < a → sumK Z (fun x => delta Z x a) (nl n) = (Z).zero
  | 0, h => by
    show (Z).add (delta Z 0 a) (Z).zero = (Z).zero
    rw [dneg (show ¬ (0 : Nat) = a from fun e => by rw [← e] at h; exact Nat.lt_irrefl 0 h)]; rfl
  | k + 1, h => by
    show sumK Z (fun x => delta Z x a) (nl k ++ [k + 1]) = (Z).zero
    rw [sumK_append, zero_nl a k (Nat.lt_of_succ_lt h)]
    show (Z).add (Z).zero ((Z).add (delta Z (k + 1) a) (Z).zero) = (Z).zero
    rw [dneg (show ¬ k + 1 = a from fun e => by rw [← e] at h; exact Nat.lt_irrefl _ h)]; rfl

theorem count_nl (a : Nat) : ∀ n, a ≤ n → sumK Z (fun x => delta Z x a) (nl n) = (Z).one
  | 0, h => by
    have h0 : a = 0 := Nat.le_antisymm h (Nat.zero_le _)
    show (Z).add (delta Z 0 a) (Z).zero = (Z).one
    rw [dpos h0.symm]; rfl
  | k + 1, h => by
    show sumK Z (fun x => delta Z x a) (nl k ++ [k + 1]) = (Z).one
    rw [sumK_append]
    show (Z).add _ ((Z).add (delta Z (k + 1) a) (Z).zero) = (Z).one
    cases Nat.lt_or_ge a (k + 1) with
    | inl hl =>
      rw [count_nl a k (Nat.le_of_lt_succ hl), dneg (show ¬ k + 1 = a from fun e => by rw [← e] at hl; exact Nat.lt_irrefl _ hl)]; rfl
    | inr hg =>
      have he : a = k + 1 := Nat.le_antisymm h hg
      rw [zero_nl a k (by rw [he]; exact Nat.lt_succ_self k), dpos he.symm]; rfl

def pairs {A B : Type} : List A → List B → List (A × B)
  | [], _ => []
  | a :: as, bs => bs.map (fun b => (a, b)) ++ pairs as bs

theorem sumK_pairs {A B : Type} (f : A × B → Int) (bs : List B) : ∀ as : List A,
    sumK Z f (pairs as bs) = sumK Z (fun a => sumK Z (fun b => f (a, b)) bs) as
  | [] => rfl
  | a :: as => by
    show sumK Z f (bs.map (fun b => (a, b)) ++ pairs as bs) = (Z).add _ _
    rw [sumK_append, sumK_map, sumK_pairs f bs as]

def dp (n : Nat) : List (Nat × Nat) := pairs (nl n) (nl n)

theorem count_dp (z : Nat × Nat) (n : Nat) (h1 : z.1 ≤ n) (h2 : z.2 ≤ n) :
    sumK Z (fun x => delta Z x z) (dp n) = (Z).one := by
  unfold dp; rw [sumK_pairs]
  have e : sumK Z (fun a => sumK Z (fun b => delta Z (a, b) z) (nl n)) (nl n)
      = sumK Z (fun a => (Z).mul (delta Z a z.1) (sumK Z (fun b => delta Z b z.2) (nl n))) (nl n) :=
    sumK_ext Z _ _ (fun a => by rw [mul_sumK]; exact sumK_ext Z _ _ (fun b => delta_pair (a, b) z) _) _
  rw [e, sumK_ext Z _ _ (fun a => by rw [count_nl z.2 n h2]), ← sumK_mul, count_nl z.1 n h1]; lib_ring

theorem pick_dp (F : Nat × Nat → Int) (z : Nat × Nat) (n : Nat) (h1 : z.1 ≤ n) (h2 : z.2 ≤ n) :
    sumK Z (fun x => (Z).mul (delta Z x z) (F x)) (dp n) = F z := by
  rw [delta_sum, count_dp z n h1 h2, (Z).one_mul]

theorem pull (Gf H : Nat × Nat → Int) (c : Int) (l : List (Nat × Nat)) :
    sumK Z (fun z => (Z).mul (Gf z) ((Z).mul c (H z))) l = (Z).mul c (sumK Z (fun z => (Z).mul (Gf z) (H z)) l) := by
  rw [mul_sumK]
  exact sumK_ext Z _ _ (fun z => by
    show (Z).mul (Gf z) ((Z).mul c (H z)) = (Z).mul c ((Z).mul (Gf z) (H z))
    lib_ring) l

theorem le_of_mul (a b n : Nat) (hn : 0 < n) (h : a * b = n) : a ≤ n := by
  cases b with
  | zero =>
    have h0 : n = 0 := h.symm
    rw [h0] at hn; exact absurd hn (Nat.lt_irrefl 0)
  | succ b =>
    calc a ≤ a + a * b := le_add' a (a * b)
      _ = n := by rw [← h]; lib_nat

theorem le_of_mul' (a b n : Nat) (hn : 0 < n) (h : a * b = n) : b ≤ n :=
  le_of_mul b a n hn (by rw [← h]; lib_nat)

theorem mul_pos' {m n : Nat} (hm : 0 < m) (hn : 0 < n) : 0 < m * n := by
  cases m with
  | zero => exact absurd hm (Nat.lt_irrefl 0)
  | succ m =>
    cases n with
    | zero => exact absurd hn (Nat.lt_irrefl 0)
    | succ n =>
      rw [show (m + 1) * (n + 1) = (m * n + m + n) + 1 by lib_nat]
      exact Nat.zero_lt_succ _

/-- Multiplicative on coprime positive arguments. -/
def Mult (f : Nat → Int) : Prop := ∀ a b, 0 < a → 0 < b → Cop a b → f (a * b) = (Z).mul (f a) (f b)

def cv (f g : Nat → Int) (n : Nat) : Int :=
  sumK Z (fun x => (Z).mul (delta Z (x.1 * x.2) n) ((Z).mul (f x.1) (g x.2))) (dp n)

def kt (m n : Nat) (z x y : Nat × Nat) : Int :=
  (Z).mul (delta Z z (x.1 * y.1, x.2 * y.2)) ((Z).mul (delta Z (x.1 * x.2) m) (delta Z (y.1 * y.2) n))

def Kc (m n : Nat) (z : Nat × Nat) : Int := sumK Z (fun x => sumK Z (fun y => kt m n z x y) (dp n)) (dp m)

/-- **The counting step**: Σ_{x, y} [z = (x₁y₁, x₂y₂)] [x₁x₂ = m] [y₁y₂ = n] = [z₁z₂ = m n]. -/
theorem kc (m n : Nat) (hm : 0 < m) (hn : 0 < n) (hc : Cop m n) (z : Nat × Nat) :
    Kc m n z = delta Z (z.1 * z.2) (m * n) := by
  by_cases hz : z.1 * z.2 = m * n
  · obtain ⟨d₁, e₁, d₂, e₂, h1, h2, hd, he⟩ := exists_ m n z.1 z.2 hm hn hz
    have pt : ∀ x y, kt m n z x y = (Z).mul (delta Z x (d₁, e₁)) (delta Z y (d₂, e₂)) := fun x y => by
      by_cases hall : z = (x.1 * y.1, x.2 * y.2) ∧ x.1 * x.2 = m ∧ y.1 * y.2 = n
      · obtain ⟨hzz, hx, hy⟩ := hall
        have hd' : d₁ * d₂ = x.1 * y.1 := by rw [← hd, hzz]
        have he' : e₁ * e₂ = x.2 * y.2 := by rw [← he, hzz]
        obtain ⟨u1, u2, u3, u4⟩ := unique m n hm hn hc d₁ e₁ d₂ e₂ x.1 x.2 y.1 y.2 h1 h2 hx hy hd' he'
        have ex : x = (d₁, e₁) := Prod.ext u1.symm u2.symm
        have ey : y = (d₂, e₂) := Prod.ext u3.symm u4.symm
        unfold kt
        rw [dpos hzz, dpos hx, dpos hy, dpos ex, dpos ey]; lib_ring
      · have l0 : kt m n z x y = (Z).zero := by
          unfold kt
          by_cases hzz : z = (x.1 * y.1, x.2 * y.2)
          · by_cases hx : x.1 * x.2 = m
            · by_cases hy : y.1 * y.2 = n
              · exact absurd ⟨hzz, hx, hy⟩ hall
              · rw [dneg hy]; lib_ring
            · rw [dneg hx]; lib_ring
          · rw [dneg hzz]; lib_ring
        have r0 : (Z).mul (delta Z x (d₁, e₁)) (delta Z y (d₂, e₂)) = (Z).zero := by
          by_cases ex : x = (d₁, e₁)
          · by_cases ey : y = (d₂, e₂)
            · exfalso
              apply hall
              refine ⟨?_, ?_, ?_⟩
              · rw [ex, ey]; exact Prod.ext hd he
              · rw [ex]; exact h1
              · rw [ey]; exact h2
            · rw [dneg ey]; lib_ring
          · rw [dneg ex]; lib_ring
        rw [l0, r0]
    have hsplit : sumK Z (fun x => sumK Z (fun y => (Z).mul (delta Z x (d₁, e₁)) (delta Z y (d₂, e₂))) (dp n)) (dp m)
        = (Z).mul (sumK Z (fun x => delta Z x (d₁, e₁)) (dp m)) (sumK Z (fun y => delta Z y (d₂, e₂)) (dp n)) := by
      rw [sumK_mul]
      exact sumK_ext Z _ _ (fun x => (mul_sumK Z _ _ _).symm) _
    unfold Kc
    rw [sumK_ext Z _ _ (fun x => sumK_ext Z _ _ (fun y => pt x y) (dp n)) (dp m), hsplit,
      count_dp (d₁, e₁) m (le_of_mul d₁ e₁ m hm h1) (le_of_mul' d₁ e₁ m hm h1),
      count_dp (d₂, e₂) n (le_of_mul d₂ e₂ n hn h2) (le_of_mul' d₂ e₂ n hn h2), dpos hz]
    lib_ring
  · have pt0 : ∀ x y, kt m n z x y = (Z).zero := fun x y => by
      unfold kt
      by_cases hzz : z = (x.1 * y.1, x.2 * y.2)
      · by_cases hx : x.1 * x.2 = m
        · by_cases hy : y.1 * y.2 = n
          · exfalso
            apply hz
            calc z.1 * z.2 = (x.1 * y.1) * (x.2 * y.2) := by rw [hzz]
              _ = (x.1 * x.2) * (y.1 * y.2) := by lib_nat
              _ = m * n := by rw [hx, hy]
          · rw [dneg hy]; lib_ring
        · rw [dneg hx]; lib_ring
      · rw [dneg hzz]; lib_ring
    have row : ∀ x, sumK Z (fun y => kt m n z x y) (dp n) = (Z).zero :=
      fun x => (sumK_ext Z _ _ (fun y => pt0 x y) (dp n)).trans (zsum _)
    unfold Kc
    rw [sumK_ext Z _ _ row (dp m), zsum, dneg hz]

def U (f g : Nat → Int) (m n : Nat) (x y z : Nat × Nat) : Int :=
  (Z).mul (delta Z z (x.1 * y.1, x.2 * y.2)) ((Z).mul ((Z).mul (delta Z (x.1 * x.2) m) (delta Z (y.1 * y.2) n)) ((Z).mul (f z.1) (g z.2)))

/-- **Convolution of multiplicative functions is multiplicative.** -/
theorem conv_mult (f g : Nat → Int) (hf : Mult f) (hg : Mult g) (m n : Nat) (hm : 0 < m) (hn : 0 < n) (hc : Cop m n) :
    cv f g (m * n) = (Z).mul (cv f g m) (cv f g n) := by
  have hmn : 0 < m * n := mul_pos' hm hn
  have claim : ∀ x y : Nat × Nat,
      (Z).mul ((Z).mul (delta Z (x.1 * x.2) m) ((Z).mul (f x.1) (g x.2))) ((Z).mul (delta Z (y.1 * y.2) n) ((Z).mul (f y.1) (g y.2)))
        = sumK Z (fun z => U f g m n x y z) (dp (m * n)) := fun x y => by
    refine Eq.trans ?_ (pull (fun z => delta Z z (x.1 * y.1, x.2 * y.2)) (fun z => (Z).mul (f z.1) (g z.2))
      ((Z).mul (delta Z (x.1 * x.2) m) (delta Z (y.1 * y.2) n)) (dp (m * n))).symm
    by_cases hx : x.1 * x.2 = m
    · by_cases hy : y.1 * y.2 = n
      · have hq : (x.1 * y.1) * (x.2 * y.2) = m * n := by rw [← hx, ← hy]; lib_nat
        have hp := pick_dp (fun z => (Z).mul (f z.1) (g z.2)) (x.1 * y.1, x.2 * y.2) (m * n)
          (le_of_mul _ _ _ hmn hq) (le_of_mul' _ _ _ hmn hq)
        rw [hp]
        show (Z).mul ((Z).mul (delta Z (x.1 * x.2) m) ((Z).mul (f x.1) (g x.2))) ((Z).mul (delta Z (y.1 * y.2) n) ((Z).mul (f y.1) (g y.2)))
          = (Z).mul ((Z).mul (delta Z (x.1 * x.2) m) (delta Z (y.1 * y.2) n)) ((Z).mul (f (x.1 * y.1)) (g (x.2 * y.2)))
        have px1 : 0 < x.1 := pos_of_mul hm hx.symm
        have px2 : 0 < x.2 := pos_of_mul (b := x.1) hm (by rw [← hx]; lib_nat)
        have py1 : 0 < y.1 := pos_of_mul hn hy.symm
        have py2 : 0 < y.2 := pos_of_mul (b := y.1) hn (by rw [← hy]; lib_nat)
        have c1 : Cop x.1 y.1 := fun k k1 k2 => hc k (dvd_trans' k1 ⟨x.2, hx.symm⟩) (dvd_trans' k2 ⟨y.2, hy.symm⟩)
        have c2 : Cop x.2 y.2 := fun k k1 k2 =>
          hc k (dvd_trans' k1 ⟨x.1, by rw [← hx]; lib_nat⟩) (dvd_trans' k2 ⟨y.1, by rw [← hy]; lib_nat⟩)
        rw [hf x.1 y.1 px1 py1 c1, hg x.2 y.2 px2 py2 c2]
        lib_ring
      · rw [dneg hy]; lib_ring
    · rw [dneg hx]; lib_ring
  have step1 : (Z).mul (cv f g m) (cv f g n)
      = sumK Z (fun x => sumK Z (fun y => (Z).mul ((Z).mul (delta Z (x.1 * x.2) m) ((Z).mul (f x.1) (g x.2)))
          ((Z).mul (delta Z (y.1 * y.2) n) ((Z).mul (f y.1) (g y.2)))) (dp n)) (dp m) := by
    unfold cv; rw [sumK_mul]
    exact sumK_ext Z _ _ (fun x => mul_sumK Z _ _ _) _
  have step2 := sumK_ext Z _ (fun x => sumK Z (fun y => sumK Z (fun z => U f g m n x y z) (dp (m * n))) (dp n))
    (fun x => sumK_ext Z _ _ (fun y => claim x y) (dp n)) (dp m)
  have step3 : sumK Z (fun x => sumK Z (fun y => sumK Z (fun z => U f g m n x y z) (dp (m * n))) (dp n)) (dp m)
      = sumK Z (fun z => sumK Z (fun x => sumK Z (fun y => U f g m n x y z) (dp n)) (dp m)) (dp (m * n)) := by
    rw [sumK_ext Z _ _ (fun x => sumK_swap Z (fun y z => U f g m n x y z) (dp (m * n)) (dp n)) (dp m)]
    exact sumK_swap Z (fun x z => sumK Z (fun y => U f g m n x y z) (dp n)) (dp (m * n)) (dp m)
  have step4 : sumK Z (fun z => sumK Z (fun x => sumK Z (fun y => U f g m n x y z) (dp n)) (dp m)) (dp (m * n))
      = sumK Z (fun z => (Z).mul (delta Z (z.1 * z.2) (m * n)) ((Z).mul (f z.1) (g z.2))) (dp (m * n)) := by
    refine sumK_ext Z _ _ (fun z => ?_) _
    rw [← kc m n hm hn hc z]
    unfold Kc
    rw [sumK_mul]
    refine sumK_ext Z _ _ (fun x => ?_) _
    rw [sumK_mul]
    exact sumK_ext Z _ _ (fun y => by unfold U kt; lib_ring) _
  exact (step1.trans (step2.trans (step3.trans step4))).symm

end ConvMult

#print axioms ConvMult.dpos
#print axioms ConvMult.dneg
#print axioms ConvMult.zsum
#print axioms ConvMult.delta_pair
#print axioms ConvMult.nl
#print axioms ConvMult.zero_nl
#print axioms ConvMult.count_nl
#print axioms ConvMult.pairs
#print axioms ConvMult.sumK_pairs
#print axioms ConvMult.dp
#print axioms ConvMult.count_dp
#print axioms ConvMult.pick_dp
#print axioms ConvMult.pull
#print axioms ConvMult.le_of_mul
#print axioms ConvMult.le_of_mul'
#print axioms ConvMult.mul_pos'
#print axioms ConvMult.Mult
#print axioms ConvMult.cv
#print axioms ConvMult.kt
#print axioms ConvMult.Kc
#print axioms ConvMult.kc
#print axioms ConvMult.U
#print axioms ConvMult.conv_mult
