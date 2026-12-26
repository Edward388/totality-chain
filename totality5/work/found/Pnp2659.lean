/-
  T330 piece 2659. found/Pnp2659 -- W53s attack (r), step r2: a MOD_6 top over period-2 gates needs exponentially many gates.
  Windows of two inputs: in window b the selection selP marks the inputs whose coefficients in the affine form of
  Pnp2657 have even total (both if the two parities agree, else the even one), so every block sum is even (sel_even)
  and every window keeps a marked input (sel_ne). After the substitution of Pnp2647 (x_{2b}, x_{2b+1} := y_b or true)
  the parity of the count is a constant; at y = all true the top accepts, so the parity condition always holds and
  the top MOD_6 with accepting set {0} becomes the period-3 test md 3 = 0 (md6_of_md2). The substituted gates are
  period-6 functions of linear forms (Pnp2651), so Pnp2589.w53g_and applies on B = N / 2 inputs (w53r_and):
      2^B <= 1 + K + K^2,  K = 1 + t * 4 (1 + 2B + 4B^2).
  This is a known kind of bound (AND needs exponential size when the bottom gates have prime-power modulus; IKK's
  introduction, original checked, cites Barrington-Straubing-Therien and Barrington-Beigel-Rudich, whose originals
  are not checked here); it is proved here inside the chain.
    * p2, md2_add00, md2_add11, bsum2, sel_even, sel_ne, lsum_even, lt6, md6_of_md2, per2_6, w53r_and.
  CIC dependence: none.
-/
import found.Pnp2658
namespace Found.Pnp2659
set_option autoImplicit false
open LibMod (md dv)
open Found.Pnp2579 (Gate gval)
open Found.Pnp2578 (lsum)
open Found.Pnp2647 (sumF bsum rsum xs lsum_xs)
open Found.Pnp2651 (tg)
open Found.Pnp2657 (e0s bco cnt_par)

theorem p2 : 0 < 2 := Nat.succ_pos 1

theorem md2_add00 (u v : Nat) (hu : md 2 u = 0) (hv : md 2 v = 0) : md 2 (u + v) = 0 := by
  rw [LibMod.md_add p2, hu, hv]; rfl

theorem md2_add11 (u v : Nat) (hu : md 2 u = 1) (hv : md 2 v = 1) : md 2 (u + v) = 0 := by
  rw [LibMod.md_add p2, hu, hv]; rfl

/-- Marked inputs of window b: those whose coefficients have even total. -/
def selP (bc : Nat -> Nat) (b r : Nat) : Bool :=
  cond (Nat.beq r 0)
    (Nat.beq (md 2 (bc (2 * b))) (md 2 (bc (2 * b + 1))) || Nat.beq (md 2 (bc (2 * b))) 0)
    (Nat.beq (md 2 (bc (2 * b))) (md 2 (bc (2 * b + 1))) || Nat.beq (md 2 (bc (2 * b + 1))) 0)

theorem bsum2 (sel : Nat -> Nat -> Bool) (a : Nat -> Nat) (b : Nat) :
    bsum sel 2 a b = 0 + cond (sel b 0) (a (2 * b)) 0 + cond (sel b 1) (a (2 * b + 1)) 0 := rfl

/-- **Every block sum is even.** -/
theorem sel_even (bc : Nat -> Nat) (b : Nat) : md 2 (bsum (selP bc) 2 bc b) = 0 := by
  rw [bsum2, Nat.zero_add]
  have s0 : selP bc b 0 = (Nat.beq (md 2 (bc (2 * b))) (md 2 (bc (2 * b + 1))) || Nat.beq (md 2 (bc (2 * b))) 0) := rfl
  have s1 : selP bc b 1 = (Nat.beq (md 2 (bc (2 * b))) (md 2 (bc (2 * b + 1))) || Nat.beq (md 2 (bc (2 * b + 1))) 0) := rfl
  rw [s0, s1]
  cases Found.Pnp2656.lt2 _ (LibMod.md_lt p2 (bc (2 * b))) with
  | inl hp =>
    cases Found.Pnp2656.lt2 _ (LibMod.md_lt p2 (bc (2 * b + 1))) with
    | inl hq => rw [hp, hq]; exact md2_add00 _ _ hp hq
    | inr hq => rw [hp, hq]; exact md2_add00 _ _ hp rfl
  | inr hp =>
    cases Found.Pnp2656.lt2 _ (LibMod.md_lt p2 (bc (2 * b + 1))) with
    | inl hq => rw [hp, hq]; exact md2_add00 _ _ rfl hq
    | inr hq => rw [hp, hq]; exact md2_add11 _ _ hp hq

/-- **Every window keeps a marked input.** -/
theorem sel_ne (bc : Nat -> Nat) (b : Nat) : Found.Pnp2643.anyB (selP bc b) 2 = true := by
  cases Found.Pnp2656.lt2 _ (LibMod.md_lt p2 (bc (2 * b))) with
  | inl hp => exact Found.Pnp2643.anyB_true _ 2 0 (Nat.succ_pos 1) (by
      show (Nat.beq (md 2 (bc (2 * b))) (md 2 (bc (2 * b + 1))) || Nat.beq (md 2 (bc (2 * b))) 0) = true
      rw [hp]; cases Nat.beq 0 (md 2 (bc (2 * b + 1))) <;> rfl)
  | inr hp =>
    cases Found.Pnp2656.lt2 _ (LibMod.md_lt p2 (bc (2 * b + 1))) with
    | inl hq => exact Found.Pnp2643.anyB_true _ 2 1 (Nat.lt_succ_self 1) (by
        show (Nat.beq (md 2 (bc (2 * b))) (md 2 (bc (2 * b + 1))) || Nat.beq (md 2 (bc (2 * b + 1))) 0) = true
        rw [hp, hq]; rfl)
    | inr hq => exact Found.Pnp2643.anyB_true _ 2 0 (Nat.succ_pos 1) (by
        show (Nat.beq (md 2 (bc (2 * b))) (md 2 (bc (2 * b + 1))) || Nat.beq (md 2 (bc (2 * b))) 0) = true
        rw [hp, hq]; rfl)

theorem lsum_even (a : Nat -> Nat) (y : Nat -> Bool) : forall B, (forall b, b < B -> md 2 (a b) = 0) -> md 2 (lsum a y B) = 0
  | 0, _ => rfl
  | B + 1, h => by
    show md 2 (lsum a y B + cond (y B) (a B) 0) = 0
    apply md2_add00 _ _ (lsum_even a y B (fun b hb => h b (Nat.lt_succ_of_lt hb)))
    cases y B
    · rfl
    · exact h B (Nat.lt_succ_self B)

theorem lt6 (r : Nat) (h : r < 6) : r = 0 \/ r = 1 \/ r = 2 \/ r = 3 \/ r = 4 \/ r = 5 := by
  match r, h with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr (Or.inl rfl)
  | 2, _ => exact Or.inr (Or.inr (Or.inl rfl))
  | 3, _ => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | 4, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  | 5, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  | k + 6, h => exact absurd h (Nat.not_lt_of_le (Nat.le_add_left 6 k))

/-- With an even value, the MOD_6 test {0} is the MOD_3 test {0}. -/
theorem md6_of_md2 (v : Nat) (h : md 2 v = 0) : Nat.beq (md 6 v) 0 = Nat.beq (md 3 v) 0 := by
  have hs : v = md 6 v + 6 * dv 6 v := by rw [Nat.add_comm]; exact LibMod.spec 6 v
  have e2 : md 2 v = md 2 (md 6 v) := by
    have h2 : v = md 6 v + 2 * (3 * dv 6 v) := hs.trans (by lib_nat)
    calc md 2 v = md 2 (md 6 v + 2 * (3 * dv 6 v)) := congrArg (md 2) h2
      _ = md 2 (md 6 v) := LibMod.md_add_mul p2 _ _
  have e3 : md 3 v = md 3 (md 6 v) := by
    have h3 : v = md 6 v + 3 * (2 * dv 6 v) := hs.trans (by lib_nat)
    calc md 3 v = md 3 (md 6 v + 3 * (2 * dv 6 v)) := congrArg (md 3) h3
      _ = md 3 (md 6 v) := LibMod.md_add_mul (Nat.succ_pos 2) _ _
  rw [e3]
  rw [e2] at h
  rcases lt6 _ (LibMod.md_lt (Nat.succ_pos 5) v) with r | r | r | r | r | r <;> rw [r] <;> rw [r] at h <;>
    first | rfl | exact nomatch h

theorem per2_6 (F : Nat -> Bool) (hp : forall v, F (v + 2) = F v) (v : Nat) : F (v + 6) = F v := by
  rw [show v + 6 = v + 2 + 2 + 2 from rfl, hp, hp, hp]

/-- **A MOD_6 top over period-2 gates needs exponentially many gates for AND.** -/
theorem w53r_and (B c : Nat) (gs : List Gate) (hp : forall g, List.Mem g gs -> forall v, g.2 (v + 2) = g.2 v)
    (hC : forall x, Nat.beq (md 6 (c + Found.Pnp2589.cnt (2 * B) x gs)) 0 = LibAccDagAnd.andB x (2 * B)) :
    2 ^ B ≤ 1 + ((1 + gs.length * (4 * (1 + (2 * B + 2 * B * (2 * B))))) +
      (1 + gs.length * (4 * (1 + (2 * B + 2 * B * (2 * B))))) * (1 + gs.length * (4 * (1 + (2 * B + 2 * B * (2 * B)))))) := by
  let sel := selP (bco gs)
  let gs' := gs.map (tg sel 2 B)
  have hlen : gs'.length = gs.length := Found.Pnp2653.len_mapT _ gs
  -- the parity of the count after the substitution is a constant
  have hpar : forall y, md 2 (c + Found.Pnp2589.cnt (2 * B) (xs sel B 2 y) gs) = md 2 (c + e0s gs + rsum sel 2 (bco gs) B) := by
    intro y
    rw [LibMod.md_add p2, cnt_par (2 * B) _ gs hp, <- LibMod.md_add p2]
    rw [lsum_xs sel 1 y (bco gs) B B (Nat.le_refl B)]
    rw [show c + (e0s gs + (lsum (bsum sel 2 (bco gs)) y B + rsum sel 2 (bco gs) B)) =
      (c + e0s gs + rsum sel 2 (bco gs) B) + lsum (bsum sel 2 (bco gs)) y B by lib_nat]
    rw [LibMod.md_add p2, lsum_even _ y B (fun b _ => sel_even (bco gs) b), Nat.add_zero, LibMod.md_md p2]
  have hand : forall y, LibAccDagAnd.andB (xs sel B 2 y) (2 * B) = LibAccDagAnd.andB y B := fun y =>
    Found.Pnp2649.and_xs sel 1 y B (fun b _ => sel_ne (bco gs) b) B (Nat.le_refl B)
  -- at y = all true the top accepts, so the constant parity is 0
  have h0 : md 2 (c + e0s gs + rsum sel 2 (bco gs) B) = 0 := by
    have t1 := hC (xs sel B 2 (fun _ => true))
    rw [hand, Found.Pnp2617.andB_true] at t1
    have t2 : md 6 (c + Found.Pnp2589.cnt (2 * B) (xs sel B 2 (fun _ => true)) gs) = 0 := LibMod.beq_true t1
    rw [<- hpar (fun _ => true)]
    have hs := LibMod.spec 6 (c + Found.Pnp2589.cnt (2 * B) (xs sel B 2 (fun _ => true)) gs)
    rw [t2, Nat.add_zero, show 6 * dv 6 (c + Found.Pnp2589.cnt (2 * B) (xs sel B 2 (fun _ => true)) gs) =
      2 * (3 * dv 6 (c + Found.Pnp2589.cnt (2 * B) (xs sel B 2 (fun _ => true)) gs)) by lib_nat] at hs
    rw [hs, show 2 * (3 * dv 6 (c + Found.Pnp2589.cnt (2 * B) (xs sel B 2 (fun _ => true)) gs)) =
      0 + 2 * (3 * dv 6 (c + Found.Pnp2589.cnt (2 * B) (xs sel B 2 (fun _ => true)) gs)) from (Nat.zero_add _).symm,
      LibMod.md_add_mul p2]
    rfl
  have hT : forall v, (fun v => Nat.beq (md 3 v) 0) (v + 3) = (fun v => Nat.beq (md 3 v) 0) v := fun v => by
    show Nat.beq (md 3 (v + 3 * 1)) 0 = Nat.beq (md 3 v) 0
    rw [LibMod.md_add_mul (Nat.succ_pos 2)]
  have r := Found.Pnp2589.w53g_and B c (fun v => Nat.beq (md 3 v) 0) hT gs'
    (fun g' hg' => by
      obtain ⟨g, hg, e⟩ := Found.Pnp2653.mem_mapT _ g' gs hg'
      rw [<- e]
      exact Found.Pnp2651.tg_per sel 2 B g (per2_6 g.2 (hp g hg)))
    (fun y => by
      show Nat.beq (md 3 (c + Found.Pnp2589.cnt B y (gs.map (tg sel (1 + 1) B)))) 0 = LibAccDagAnd.andB y B
      rw [Found.Pnp2651.cnt_tg sel 1 B y gs]
      rw [<- md6_of_md2 _ (by rw [hpar y]; exact h0)]
      rw [<- hand y]
      exact hC (xs sel B 2 y))
  rw [hlen] at r
  exact r

end Found.Pnp2659

#print axioms Found.Pnp2659.p2
#print axioms Found.Pnp2659.md2_add00
#print axioms Found.Pnp2659.md2_add11
#print axioms Found.Pnp2659.bsum2
#print axioms Found.Pnp2659.sel_even
#print axioms Found.Pnp2659.sel_ne
#print axioms Found.Pnp2659.lsum_even
#print axioms Found.Pnp2659.lt6
#print axioms Found.Pnp2659.md6_of_md2
#print axioms Found.Pnp2659.per2_6
#print axioms Found.Pnp2659.w53r_and
