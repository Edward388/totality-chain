/-
  T330 piece 2515. found/Pnp2515 -- W37 tool (cc), step 17: the depth-3 bound in terms of size, middle fan-in t and
  bottom fan-in.
  Walls: W51 closed by Pnp2511 for any depth-3 MOD_6 o ANY o MOD_6 formula (a bottom gate shared by several middle
  gates is simply listed in each of them). Here the counts of Pnp2511 are bounded by the shape alone: with s middle gates,
  each reading at most t bottom gates of fan-in at most d, prdM M <= s (11 + 18 d)^t and
  prdM3 M <= s (5 + 6 (1 + 2d)^2)^t (prdM_le, prdM3_le), so a formula computing AND_n has
  3^n <= 2^n (1 + s (11 + 18 d)^t) or 2^n <= (1 + s (5 + 6 (1 + 2d)^2)^t)^2 (dep3_shape). The bound is exponential in
  n as long as t log d is o(n); the case t >= n / log n is the new wall W52.
    * ShapeG, ShapeM, pow_mono, prd_le, prd3_le, prdM_le, prdM3_le, dep3_shape.
  CIC dependence: none.
-/
import found.Pnp2511
import lib.Semi
namespace Found.Pnp2515
set_option autoImplicit false
open Found.Pnp2493 (andB)
open Found.Pnp2496 (BG)
open Found.Pnp2501 (prd)
open Found.Pnp2503 (prd3)
open Found.Pnp2508 (Mid prdM)
open Found.Pnp2510 (prdM3 VMs)
open Found.Pnp2511 (top63 dep3_mod6)

/-- Every bottom gate in G has fan-in at most d. -/
def ShapeG (d : Nat) : List BG -> Prop
  | [] => True
  | g :: G => g.1.length <= d /\ ShapeG d G

/-- Every middle gate reads at most t bottom gates, each of fan-in at most d. -/
def ShapeM (t d : Nat) : List Mid -> Prop
  | [] => True
  | m :: M => (m.2.length <= t /\ ShapeG d m.2) /\ ShapeM t d M

theorem pow_mono (b : Nat) (hb : 1 <= b) : forall a c : Nat, a <= c -> b ^ a <= b ^ c
  | a, 0, h => by rw [Nat.le_antisymm h (Nat.zero_le a)]; exact Nat.le_refl _
  | a, c + 1, h => by
    cases Nat.lt_or_ge a (c + 1) with
    | inl hl =>
      have ih := pow_mono b hb a c (Nat.le_of_lt_succ hl)
      have e : b ^ (c + 1) = b ^ c * b := rfl
      rw [e]
      exact Nat.le_trans ih (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ hb))
    | inr hg => rw [Nat.le_antisymm h hg]; exact Nat.le_refl _

theorem prd_le (d : Nat) : forall G : List BG, ShapeG d G -> prd G <= (11 + 18 * d) ^ G.length
  | [], _ => Nat.le_refl 1
  | g :: G, h => by
    show (11 + 18 * g.1.length) * prd G <= (11 + 18 * d) ^ G.length * (11 + 18 * d)
    rw [Nat.mul_comm _ (11 + 18 * d)]
    exact Nat.mul_le_mul (Nat.add_le_add_left (Nat.mul_le_mul_left 18 h.1) 11) (prd_le d G h.2)

theorem prd3_le (d : Nat) : forall G : List BG, ShapeG d G -> prd3 G <= (5 + 6 * ((1 + 2 * d) * (1 + 2 * d))) ^ G.length
  | [], _ => Nat.le_refl 1
  | g :: G, h => by
    show (5 + 6 * ((1 + 2 * g.1.length) * (1 + 2 * g.1.length))) * prd3 G <=
      (5 + 6 * ((1 + 2 * d) * (1 + 2 * d))) ^ G.length * (5 + 6 * ((1 + 2 * d) * (1 + 2 * d)))
    rw [Nat.mul_comm _ (5 + 6 * ((1 + 2 * d) * (1 + 2 * d)))]
    have h1 : 1 + 2 * g.1.length <= 1 + 2 * d := Nat.add_le_add_left (Nat.mul_le_mul_left 2 h.1) 1
    exact Nat.mul_le_mul (Nat.add_le_add_left (Nat.mul_le_mul_left 6 (Nat.mul_le_mul h1 h1)) 5) (prd3_le d G h.2)

theorem prdM_le (t d : Nat) : forall M : List Mid, ShapeM t d M -> prdM M <= M.length * (11 + 18 * d) ^ t
  | [], _ => Nat.zero_le _
  | m :: M, h => by
    show prd m.2 + prdM M <= (M.length + 1) * (11 + 18 * d) ^ t
    have h1 : prd m.2 <= (11 + 18 * d) ^ t :=
      Nat.le_trans (prd_le d m.2 h.1.2) (pow_mono _ (Nat.le_trans (Nat.le_add_right 1 10) (Nat.le_add_right 11 _)) _ _ h.1.1)
    have e : (M.length + 1) * (11 + 18 * d) ^ t = (11 + 18 * d) ^ t + M.length * (11 + 18 * d) ^ t := by
      generalize (11 + 18 * d) ^ t = p; generalize M.length = q; lib_nat
    rw [e]
    exact Nat.add_le_add h1 (prdM_le t d M h.2)

theorem prdM3_le (t d : Nat) : forall M : List Mid, ShapeM t d M ->
    prdM3 M <= M.length * (5 + 6 * ((1 + 2 * d) * (1 + 2 * d))) ^ t
  | [], _ => Nat.zero_le _
  | m :: M, h => by
    show prd3 m.2 + prdM3 M <= (M.length + 1) * (5 + 6 * ((1 + 2 * d) * (1 + 2 * d))) ^ t
    have hb : 1 <= 5 + 6 * ((1 + 2 * d) * (1 + 2 * d)) := Nat.le_trans (Nat.le_add_right 1 4) (Nat.le_add_right 5 _)
    have h1 : prd3 m.2 <= (5 + 6 * ((1 + 2 * d) * (1 + 2 * d))) ^ t :=
      Nat.le_trans (prd3_le d m.2 h.1.2) (pow_mono _ hb _ _ h.1.1)
    have e : (M.length + 1) * (5 + 6 * ((1 + 2 * d) * (1 + 2 * d))) ^ t =
        (5 + 6 * ((1 + 2 * d) * (1 + 2 * d))) ^ t + M.length * (5 + 6 * ((1 + 2 * d) * (1 + 2 * d))) ^ t := by
      generalize (5 + 6 * ((1 + 2 * d) * (1 + 2 * d))) ^ t = p; generalize M.length = q; lib_nat
    rw [e]
    exact Nat.add_le_add h1 (prdM3_le t d M h.2)

/-- **A depth-3 MOD_6 o ANY o MOD_6 formula with s middle gates of fan-in <= t over bottom gates of fan-in <= d
    computing AND_n.** -/
theorem dep3_shape (n t d : Nat) (M : List Mid) (k0 : Nat) (hv : VMs n M) (hs : ShapeM t d M)
    (h : forall x : List Bool, x.length = n -> top63 M k0 x = andB x) :
    3 ^ n <= 2 ^ n * (1 + M.length * (11 + 18 * d) ^ t) \/
    2 ^ n <= (1 + M.length * (5 + 6 * ((1 + 2 * d) * (1 + 2 * d))) ^ t) *
      (1 + M.length * (5 + 6 * ((1 + 2 * d) * (1 + 2 * d))) ^ t) := by
  cases dep3_mod6 n M k0 hv h with
  | inl a => exact Or.inl (Nat.le_trans a (Nat.mul_le_mul_left _ (Nat.add_le_add_left (prdM_le t d M hs) 1)))
  | inr a =>
    have w := Nat.add_le_add_left (prdM3_le t d M hs) 1
    exact Or.inr (Nat.le_trans a (Nat.mul_le_mul w w))

end Found.Pnp2515

#print axioms Found.Pnp2515.pow_mono
#print axioms Found.Pnp2515.prd_le
#print axioms Found.Pnp2515.prd3_le
#print axioms Found.Pnp2515.prdM_le
#print axioms Found.Pnp2515.prdM3_le
#print axioms Found.Pnp2515.dep3_shape
